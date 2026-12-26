import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 83022725570691) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 56628540203047) (leaf 4342095)) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 52615184480) (leaf 131407143526599))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 130306960629837) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470490374939) (.fork (leaf 97318524526761) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 86322065858587) (leaf 462973264647)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 68727732019293))))) :=
  ⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 52232641437727) (leaf 41206341687)) (.fork (leaf 4538759) (leaf 434381398715)))) (.fork (.fork (.fork (leaf 112706183602189) (leaf 57236277)) (.fork (leaf 87421576536091) (leaf 141303956250857))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 4391265))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 43433863667727) (leaf 4407735)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 4489677) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38118957065) (.fork (leaf 4473219) (leaf 34636831121435))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (.fork (leaf 139105066770555) (leaf 4407763)) (.fork (leaf 4391291) (leaf 688339999733990169691568619526))))) :=
  ⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 4309257) (leaf 109412615250051)) (.fork (leaf 911196409186092210184163819568) (leaf 4489629)))) (.fork (.fork (leaf 467537224469) (.fork (leaf 119307817394325) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 44535523155985))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 4522401) (leaf 89618989211651))) (.fork (.fork (leaf 4506029) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 88520954880137) (leaf 53598585))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424193) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 69826438094895) (leaf 102815008776219)) (.fork (leaf 4227393) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 4489723))) (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 51809779796) (leaf 4588005))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 110511187370119))) (.fork (.fork (leaf 435992208065) (leaf 57285435)) (.fork (leaf 4407727) (leaf 119311441764505)))) (.fork (.fork (leaf 4309357) (.fork (leaf 4456857) (leaf 56367819))) (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))))) :=
  ⟨⟨⟨(monoC true 15 7 (by decide)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 476933612333) (leaf 96214717030447))) (.fork (.fork (leaf 118211661586583) (leaf 15976165094388424707)) (.fork (leaf 128108608430249) (leaf 43756789853)))) (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 861672762837928402911926779932)) (.fork (leaf 52228882915343) (leaf 4440523))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257344075) (.fork (leaf 48453926946) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 4374827)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 47832447049751) (leaf 49796268086))) (.fork (.fork (leaf 55531042021381) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 109411004637315))) (.fork (.fork (leaf 112706183635021) (leaf 4407791)) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 44964896879))) (.fork (.fork (leaf 35738356211743) (leaf 4588021)) (.fork (leaf 96210421899303) (leaf 4440533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 53565813))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 88521357598865)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411)) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)) (.fork (leaf 120407060602907) (leaf 56548065))))) :=
  ⟨⟨⟨(monoC true 16 6 (by decide)),⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374801) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53205321) (leaf 4358513))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 4391295))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 4587981) (leaf 69826975162455))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 464852542219)))) (.fork (.fork (leaf 48051224604) (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 140204578660475))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (.fork (leaf 50601672770) (leaf 134706081079523)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53008689))) (.fork (.fork (leaf 53330676293663) (leaf 4571549)) (.fork (leaf 57105189) (leaf 131403384741935))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 113809185431687)) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 96214716899371) (leaf 4211071)) (.fork (leaf 127007083520135) (leaf 53823291506))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 4342091)) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 4325697) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 4588027))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 141303956250817)))) (.fork (.fork (leaf 76425118900227) (.fork (leaf 16516663028424859803) (leaf 4260169))) (.fork (.fork (leaf 124801482776611) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 96218744217647))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 132506789388457) (leaf 655))) (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 4211023) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 473577759523) (.fork (leaf 99517816021045) (leaf 583))) (.fork (.fork (leaf 4210975) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 48856629288))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 4555177) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 91818818592899) (leaf 4342047))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 121506572230797)) (.fork (leaf 4432411) (leaf 85214231748619)))) (.fork (.fork (.fork (leaf 16079778123998781467) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067245805))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 4309265))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (.fork (leaf 72019286728707) (leaf 940910596906454227163330347068)) (.fork (leaf 4210967) (leaf 55401045)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 69825364418591))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 4571527) (leaf 4309361))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 135805189939383) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 4506061))) (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 569)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 4489643))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 98416693764227) (leaf 55253571)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 52822711) (leaf 35736342749201)) (.fork (leaf 121509793849421) (leaf 4522397))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 53331750412361) (leaf 58006419))) (.fork (.fork (leaf 107211175518211) (leaf 4555181)) (.fork (leaf 4587989) (leaf 69827243532351))))) :=
  ⟨⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 448073278175) (leaf 114912724066449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391289) (.fork (leaf 58384685) (leaf 65427317907539))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 121510330736837)) (.fork (leaf 51944013910) (leaf 629)))) (.fork (.fork (.fork (leaf 4210999) (leaf 110512261111943)) (.fork (leaf 53330676293649) (leaf 67627683438675))) (.fork (.fork (leaf 4456879) (leaf 4473241)) (.fork (leaf 124802288115811) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 62128917192777) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (leaf 111610833232003))))) :=
  ⟨⟨⟨(incC true 9 19 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 103915996995637) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 56892171)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)) (.fork (leaf 4596271) (leaf 61029942616163))))) :=
  ⟨⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 103915996749877))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 112707257376845) (leaf 4424093)))) (.fork (.fork (leaf 96218475782191) (.fork (leaf 53332287332425) (leaf 85218258313243))) (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 871577492225609516479488393296) (leaf 671))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54122937) (.fork (leaf 53331750412365) (leaf 473980461859))) (.fork (.fork (leaf 4440493) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 53332690051153)))) (.fork (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 89620063739907)) (.fork (leaf 1129071441495734758279361364040) (leaf 139104127393965))))) :=
  ⟨⟨⟨(monoC true 8 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 5218911)))) (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 96218744414255)) (.fork (leaf 141304358985919) (leaf 136904835915977))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 38655893521)))) (.fork (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 52228882915351) (leaf 114912858317003))) (.fork (.fork (leaf 132507191861423) (leaf 54431396159491)) (.fork (leaf 127008828055651) (leaf 55024167))))) :=
  ⟨⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571563) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 4473223) (leaf 53002939)) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 62129722466349) (leaf 1010224360840251973481186525208)) (.fork (leaf 138001260044443) (leaf 4342113))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 681) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 68725987057741) (leaf 99513654485043))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (.fork (leaf 4391243) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 4227345))) (.fork (.fork (leaf 140200551833775) (leaf 133)) (.fork (leaf 131405532487823) (leaf 54483429))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858316945) (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 57826173) (leaf 134702322573365))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 4587993) (leaf 91818415939715))) (.fork (.fork (leaf 121506840682651) (leaf 466194883345)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (leaf 139105066262651) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533)) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 4276531) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 102814874558491) (leaf 463107498759)))) (.fork (.fork (.fork (leaf 4342033) (leaf 1104319288916514748262167855166)) (.fork (leaf 792339658304644129070137147424) (leaf 4260217))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 65427317923927) (leaf 4243757))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 69825364353055))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 84122371432583) (leaf 53188935)))) (.fork (.fork (leaf 130306960662733) (.fork (leaf 4334095) (leaf 57252663))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 120406925860891) (leaf 901291679798411096616602468428))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873))) (.fork (.fork (leaf 55810695) (leaf 1183547452611514839356069363806)) (.fork (leaf 440556167885) (leaf 29140078338053))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538829) (.fork (leaf 66528440148023) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 38521659407)))) (.fork (.fork (leaf 4505987) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759))) (.fork (.fork (leaf 4407707) (leaf 114909770817673)) (.fork (leaf 54893079) (leaf 4211027))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4243797) (leaf 124808731320451))) (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 69825498701903)))) (.fork (.fork (leaf 4972590) (.fork (leaf 4407687) (leaf 53328528793617))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 141304358969585))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16404006515675783203) (.fork (leaf 48933703852041) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 4292961)) (.fork (leaf 679) (leaf 96216999387271)))) (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 136905775440055))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 119310501748873) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (leaf 4555249) (leaf 68725987057749)) (.fork (leaf 4424137) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 4292929)) (.fork (leaf 54712833) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 135805324288227))) (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 67627683438643)))) (.fork (.fork (leaf 53332555735117) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 53331750363153)) (.fork (leaf 127004935774343) (leaf 478275953455))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 57809787) (leaf 861672761804897222335639683100)) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 78624276406403) (leaf 708149458509379421723259224078)) (.fork (leaf 4506059) (leaf 140203773255855))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 4358523) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 4588003) (leaf 85222151577731))))) :=
  ⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 109411541508227) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 66526963769429) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 4489633) (leaf 57990033)) (.fork (leaf 4489645) (leaf 4522453))))) :=
  ⟨⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4489713) (leaf 97318390276241)) (.fork (leaf 119311307448473) (leaf 107212249784323)))) (.fork (.fork (leaf 4211019) (.fork (leaf 87421577420827) (leaf 14844950634499))) (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 447939044063) (leaf 141303956299993))))) :=
  ⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4358445) (leaf 4292989))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703)))) (.fork (.fork (leaf 130306155323469) (.fork (leaf 67627817787491) (leaf 53332287299657))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 445120127705) (leaf 53331750395921))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58219437) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 139104664461493) (leaf 861672762837914890463374573596)) (.fork (leaf 577) (leaf 4563499)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 112706183602251) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331))))) :=
  ⟨⟨⟨(monoC true 30 11 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (.fork (leaf 68727732084829) (leaf 65427854876743)) (.fork (leaf 117110136348821) (leaf 4440501)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 112707257475149)) (.fork (leaf 1064700371882249584611597336622) (leaf 86322064891931))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 443777786579))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 135804250415303)) (.fork (leaf 119311441272983) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (.fork (leaf 57629541) (leaf 4588033)) (.fork (leaf 4465183) (leaf 4506057))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882)))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 118207768879239)) (.fork (leaf 633) (leaf 110512261243017))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 99517815234611))) (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (leaf 16408563441617887363) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129))))) :=
  ⟨⟨⟨(incC true 4 8 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 44535120011273)) (.fork (leaf 103916265447477) (leaf 4243805)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 56924943)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 83022725570691) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 56628540203047) (leaf 4342095)) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 52615184480) (leaf 131407143526599))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 130306960629837) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 470490374939) (.fork (leaf 97318524526761) (leaf 107211444477955))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 86322065858587) (leaf 462973264647)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 54516201) (leaf 132505178595529))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 52232641437727) (leaf 41206341687)) (.fork (leaf 4538759) (leaf 434381398715)))) (.fork (.fork (.fork (leaf 112706183602189) (leaf 57236277)) (.fork (leaf 87421576536091) (leaf 141303956250857))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 4391265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 54225993848) (leaf 55794309)) (.fork (leaf 43433863667727) (leaf 4407735)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 4489677) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (leaf 38118957065) (.fork (leaf 4473219) (leaf 34636831121435))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (.fork (leaf 139105066770555) (leaf 4407763)) (.fork (leaf 4391291) (leaf 688339999733990169691568619526)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 4309257) (leaf 109412615250051)) (.fork (leaf 911196409186092210184163819568) (leaf 4489629)))) (.fork (.fork (leaf 467537224469) (.fork (leaf 119307817394325) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 4522401) (leaf 89618989211651))) (.fork (.fork (leaf 4506029) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 88520954880137) (leaf 53598585))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424193) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 69826438094895) (leaf 102815008776219)) (.fork (leaf 4227393) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 4489723))) (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 51809779796) (leaf 4588005))))) (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 110511187370119))) (.fork (.fork (leaf 435992208065) (leaf 57285435)) (.fork (leaf 4407727) (leaf 119311441764505)))) (.fork (.fork (leaf 4309357) (.fork (leaf 4456857) (leaf 56367819))) (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 476933612333) (leaf 96214717030447))) (.fork (.fork (leaf 118211661586583) (leaf 15976165094388424707)) (.fork (leaf 128108608430249) (leaf 43756789853)))) (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 861672762837928402911926779932)) (.fork (leaf 52228882915343) (leaf 4440523))))) (.fork (.fork (.fork (leaf 112707257344075) (.fork (leaf 48453926946) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 4374827)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 47832447049751) (leaf 49796268086))) (.fork (.fork (leaf 55531042021381) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 109411004637315))) (.fork (.fork (leaf 112706183635021) (leaf 4407791)) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 44964896879))) (.fork (.fork (leaf 35738356211743) (leaf 4588021)) (.fork (leaf 96210421899303) (leaf 4440533))))) (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 53565813))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 88521357598865)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411)) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)) (.fork (leaf 120407060602907) (leaf 56548065)))))) (.fork (.fork (.fork (.fork (leaf 4374801) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 53205321) (leaf 4358513))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 4391295))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 4587981) (leaf 69826975162455))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 464852542219)))) (.fork (.fork (leaf 48051224604) (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (.fork (leaf 50601672770) (leaf 134706081079523)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53008689))) (.fork (.fork (leaf 53330676293663) (leaf 4571549)) (.fork (leaf 57105189) (leaf 131403384741935)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 113809185431687)) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 96214716899371) (leaf 4211071)) (.fork (leaf 127007083520135) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 88521223381137) (leaf 57613155)) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 4342091)) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 4325697) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 4588027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 141303956250817)))) (.fork (.fork (leaf 76425118900227) (.fork (leaf 16516663028424859803) (leaf 4260169))) (.fork (.fork (leaf 124801482776611) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 96218744217647))))) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 132506789388457) (leaf 655))) (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 4211023) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 473577759523) (.fork (leaf 99517816021045) (leaf 583))) (.fork (.fork (leaf 4210975) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 48856629288)))))) (.fork (.fork (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 4555177) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 91818818592899) (leaf 4342047))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 121506572230797)) (.fork (leaf 4432411) (leaf 85214231748619)))) (.fork (.fork (.fork (leaf 16079778123998781467) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067245805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 4309265))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (.fork (leaf 72019286728707) (leaf 940910596906454227163330347068)) (.fork (leaf 4210967) (leaf 55401045)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 69825364418591))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 4571527) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 135805189939383) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))))) (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 4506061))) (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 569)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 4489643))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 98416693764227) (leaf 55253571)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 52822711) (leaf 35736342749201)) (.fork (leaf 121509793849421) (leaf 4522397))))) (.fork (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 53331750412361) (leaf 58006419))) (.fork (.fork (leaf 107211175518211) (leaf 4555181)) (.fork (leaf 4587989) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 45631544647683) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 448073278175) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 4391289) (.fork (leaf 58384685) (leaf 65427317907539))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 121510330736837)) (.fork (leaf 51944013910) (leaf 629)))) (.fork (.fork (.fork (leaf 4210999) (leaf 110512261111943)) (.fork (leaf 53330676293649) (leaf 67627683438675))) (.fork (.fork (leaf 4456879) (leaf 4473241)) (.fork (leaf 124802288115811) (leaf 985462536780692576485103419406)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 62128917192777) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 103915996995637) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 56892171)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)) (.fork (leaf 4596271) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 103915996749877))) (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 112707257376845) (leaf 4424093)))) (.fork (.fork (leaf 96218475782191) (.fork (leaf 53332287332425) (leaf 85218258313243))) (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 871577492225609516479488393296) (leaf 671))))) (.fork (.fork (.fork (leaf 54122937) (.fork (leaf 53331750412365) (leaf 473980461859))) (.fork (.fork (leaf 4440493) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 53332690051153)))) (.fork (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 89620063739907)) (.fork (leaf 1129071441495734758279361364040) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261))))) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 5218911)))) (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 96218744414255)) (.fork (leaf 141304358985919) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 38655893521)))) (.fork (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 52228882915351) (leaf 114912858317003))) (.fork (.fork (leaf 132507191861423) (leaf 54431396159491)) (.fork (leaf 127008828055651) (leaf 55024167))))) (.fork (.fork (.fork (leaf 4571563) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 4473223) (leaf 53002939)) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 62129722466349) (leaf 1010224360840251973481186525208)) (.fork (leaf 138001260044443) (leaf 4342113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 681) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 68725987057741) (leaf 99513654485043))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (.fork (leaf 4391243) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 56498907) (leaf 4227345))) (.fork (.fork (leaf 140200551833775) (leaf 133)) (.fork (leaf 131405532487823) (leaf 54483429))))) (.fork (.fork (.fork (leaf 114912858316945) (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 57826173) (leaf 134702322573365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 4587993) (leaf 91818415939715))) (.fork (.fork (leaf 121506840682651) (leaf 466194883345)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)))) (.fork (.fork (leaf 139105066262651) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533)) (.fork (leaf 470624609051) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 4276531) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 102814874558491) (leaf 463107498759)))) (.fork (.fork (.fork (leaf 4342033) (leaf 1104319288916514748262167855166)) (.fork (leaf 792339658304644129070137147424) (leaf 4260217))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 65427317923927) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 69825364353055))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 84122371432583) (leaf 53188935)))) (.fork (.fork (leaf 130306960662733) (.fork (leaf 4334095) (leaf 57252663))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 120406925860891) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873))) (.fork (.fork (leaf 55810695) (leaf 1183547452611514839356069363806)) (.fork (leaf 440556167885) (leaf 29140078338053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (.fork (leaf 66528440148023) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 38521659407)))) (.fork (.fork (leaf 4505987) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759))) (.fork (.fork (leaf 4407707) (leaf 114909770817673)) (.fork (leaf 54893079) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4243797) (leaf 124808731320451))) (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 69825498701903)))) (.fork (.fork (leaf 4972590) (.fork (leaf 4407687) (leaf 53328528793617))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 141304358969585)))))) (.fork (.fork (.fork (.fork (leaf 16404006515675783203) (.fork (leaf 48933703852041) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 4292961)) (.fork (leaf 679) (leaf 96216999387271)))) (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 136905775440055))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 119310501748873) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (leaf 4555249) (leaf 68725987057749)) (.fork (leaf 4424137) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 4292929)) (.fork (leaf 54712833) (leaf 137997233135739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 135805324288227))) (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 67627683438643)))) (.fork (.fork (leaf 53332555735117) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 53331750363153)) (.fork (leaf 127004935774343) (leaf 478275953455))))) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 57809787) (leaf 861672761804897222335639683100)) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 78624276406403) (leaf 708149458509379421723259224078)) (.fork (leaf 4506059) (leaf 140203773255855)))))) (.fork (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 4358523) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 4588003) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 109411541508227) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 66526963769429) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 4489633) (leaf 57990033)) (.fork (leaf 4489645) (leaf 4522453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4489713) (leaf 97318390276241)) (.fork (leaf 119311307448473) (leaf 107212249784323)))) (.fork (.fork (leaf 4211019) (.fork (leaf 87421577420827) (leaf 14844950634499))) (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 447939044063) (leaf 141303956299993))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4358445) (leaf 4292989))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703)))) (.fork (.fork (leaf 130306155323469) (.fork (leaf 67627817787491) (leaf 53332287299657))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 445120127705) (leaf 53331750395921)))))) (.fork (.fork (.fork (.fork (leaf 58219437) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 139104664461493) (leaf 861672762837914890463374573596)) (.fork (leaf 577) (leaf 4563499)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 112706183602251) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (.fork (leaf 68727732084829) (leaf 65427854876743)) (.fork (leaf 117110136348821) (leaf 4440501)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 112707257475149)) (.fork (leaf 1064700371882249584611597336622) (leaf 86322064891931))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 443777786579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 135804250415303)) (.fork (leaf 119311441272983) (leaf 643)))) (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (.fork (leaf 57629541) (leaf 4588033)) (.fork (leaf 4465183) (leaf 4506057))))) (.fork (.fork (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882)))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 118207768879239)) (.fork (leaf 633) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 99517815234611))) (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (leaf 16408563441617887363) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 44535120011273)) (.fork (leaf 103916265447477) (leaf 4243805)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 56924943)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281864,120139825651606370488330,105665760641232717844496,4376341768697282874661108975269075587125,64095750325580225478420028559422,3961659608259595000986059673664,14383355602767937,127596536630518583368,116292382422731106390089,8451416384296620163979120716,8448998237527640862274719822,8448998237509485726276882511,8451416384296690532723298385,37572784663042396140417933662114315802611823,4376345500660649946568466981563312214133,147384471680,65881030035048251191742142430974081,8212023098997335974059544707,8313575523995877288760840333,3822993396831870252159535779982,36775956623,38386765968,38923702417,40534511762,43219194003,49125494932,51273240725,51810177174,52884050071,53957922968,54494859417,55568732314,56105668763,56642605212,57179541661,58253414558,59327287455,59864223904,62548906145,64159715490,64696651939,66307461284,66844397733,170744811686,7933077041195102842633949351,1901354979497,1907260625066,127989809984170758316,15624128417435826,15575371702440115,1038482444534174224814262,8451416384314775299976958135,7824191961460051536177631417,2414432684983263628590879497600139828944789905182925,1761687081166,146312696018,170726461651,305741993610885359085577106872766697684,150605435093,145238757592,146312433881,86238722273439383881367815941645631050595296612578,147384996067,7824196683826534405822845158,281811264703101614960239757234191732968,1742373334908354721985746282562897027502314,133426352364,114098213103,88065688506734300762017215771376346345883749060855,4375833734901530607620329944518863458564,118260847290719539462,103009051139467647226119,121467608145554379021,117432083801528930587,281815159004974887521045105129060307229,252573684006177816238196290913606439198,300707184746433506198922790395136668961347834158,8153984033592630577723019569,106551312390378294972722,281815158975264327168581929053797486899,265865153430275555696232120871325012279,91719977986751634469926901208583196203020626432318,150606221632,1840079802689,535943926570914310802371699988861250,539513630661157004796986416215200068,543083334751399698791601132441538886,544868186796521045788908490554708295,15324652449206604,1797660381519,1803565961552,15320253865824593,37808897559263344393583656522289493,340303219753805023871698071311899169111,1031704150026294503215453,145237709152,1798198038882,311057201673539447808240220712296157559,148997968256,126769088193474859394,567164715057864448183450861143331205,1846523040134,1852427899272,121503641340619854217,1834710438287,306806014093868873628156406454549713856738529682,66797251107861335191704340107674,15478992077164957,1028742545631264617337248,1022249291717318855168418,15223485031092643,3070233959825051595825392325028,14682453367886246,1786386157991,14682447462109609,281811021314183953288591506789509632426,121467801659600867757,15474204284391854,15421421283807663,148459786677,744514928639442165427915797643880244210234799951090451176727767535983890875,123125328636371276220,567179788223035159498349224060588478,126764729727234609599,576414187111357934777133483536224709,576414187111357934777133483536224713,730416145139295392617681729139864373028979547398476234,70581075010332554258768285503950,1051739546661867618931154,567179788223035159498349224329023960,147386044889,3693336544184603099,4615343940339763719919879950816,15219074636550627,148995609060,122688934373,225985959985051634747715398348646781415,1051739511868956834992617,15025548778312170,126332331384838099435,127197027064102097388,148458738159,572844483021115241917425873407250928,14928779943711217,122296565148254540274,2480200796973531156179919331297732108999293392753148,127160945490525000191]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 31287425992921101889835652209022238080952707329417139988976698970255602193189222795608253580791532162567596160376523570939127697509304181102835638749723917811691348587095589018877440032538470578934591569571719803146823259897656784045159001339503761439734801971314913178087318301225023281734966856159037525401523165736090488060164314443144648166656340761507313709215626692409115855615178306485367174492653342232073079659027317129998302682407257696392583568999842026695762564313759094521537360339634235343986592866140015036901212871459150508938663585018692620079590776700793679671000338423796707080916271317314403595352090659079046347652900651065069456773676112137782312342571906212610070888748909475612359429770833239705935420540530727933103378537205106351273465955237753469481755988846253685270790725084826452706747060247907733509663541932016902330049545850690381978365658707346542750405246574527357836945239983710893330155001707972656446808521332897919020216026672690472538454691865347059638567982175424209825744521976338274785154660056878053544023400617719525929355858744066921476356726217237149686754074343136335995058239308034201723952973481039715654739193662880389023126700831103261934211559836734024930070877813896127945975359700041049838638321654776887932952809807978118276132888576546452271218591067831394039517189927039349612848495945764713488821814211158708270829404954406029630151363615062471474451324697653560184022643252675432564326994393230539421241206157576376433676584603712961026944679116693186824007609944138459961445519520391543775290952399419322289437344839751458600230237040718328866315251584886936596811731204298100307633925827719259106113192129184477187084720525260224429038587710930981391612248178907572449968751445432868341334914965747772473907598565268027872379737785597457356015768235334391869378761054368249139911669673086490214521348427639088491610984779913517525850282799819379103253261956879189215292419693488286893745605705870296581344783095334926961507964853918424022697623827411398162185987901853242738573002232855793854241431934372713639665902734822367654877471192369657204831950042450567902534960803940620136700795982975393226229015127406299361818934048123873142162027016227195000477468781527222276604747649936103107710810970118351305948414560527544138400012443287949586509530648883678839912583546708231771690051080966918652193137705747624571657666719410184036880397493390501839537782413029482070446575575431600403237226622013097597353294357905412748265131503195239469048592218639173061606204979356768292653444883306370685646887673456536549876927622422761659285921307938645422595881860566010411299426014247764095345756296515242923798109156480213497040168465172159324816095190958870209427754860188722547123257328976008272516855595372664997407281459123992143949868916547066641032338327800416319927036718239631826542595199819269846130886528689186669327735968863332100788702478913445195152909967964662419784310275106382757235111652117623554599558062625986478775425089458754686630740538600485566539880171508266372205809717409702437532723345358462792169495744577898704391774771079979148310988798272334953674901348630553099855883385739607562901774939578947213911040293782483204941540143065241059926584756841233050870921437861509841202362892737670363954140498131548015962467332764540454625036353487294114377588969411756576172904655905229610)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [127161046494980149767,1051739115552189626389000,8398524109233550761716421130,4406449951068604389518596624546099466764,126372767029025149453,4435693453753703026362570554606297911822,4479558951170266225448576537063611011600,27585295333006009325259093646643729,305740289611161949215212099532488086035,128386126751916298784,8451413137669663191098036769,124300726819,1041729071504341245628970,121503834854666342956,126764681347112178221,123918058929422537263,8451413137669733559842214448,127161042247548441142,3367337155829698736964179202615,90989004122520579011160741663113041916900956967482,3367337155239348876812875338299,70580937397031162323780108620350,88066000728069408861265608118170708138271052141119,303082807363423605350829432214898610753,567179788223030437131866354415374915,20402606663,1870148244040,41945271053836209382297112546185802,15122317612913227,572681748354758171160969712155857487,3268289863133308068728265839184,70581075010332608579074835452500,225985960004830868458990729612585734741,20589403074207529472151292857833917951619998830137348694,15623750214062681,271179793743935201531046476141237637729,145237971555,120674974606304744037,8451637450203823439483310697,303082726124846467286565897874597745258,303082563865569638664074849975632401005,46935259005056291691348917409258768979621345560441043971487004086464418432,14730843690865281,86176731781,567179827857670369173255561948762761,36854108304105374105572660860380591833289364,14590089022247573,43893531317140859200334999466349207,303082401606292808860307489078749958809,281815078043705989663732045959830704795,15623756119839388,76006292801014731719675900597689718104484476097183,115702014128148521194144,76006292801014731719675900597247140372899712733858,46710264483,281811021314183953288591506791925551780,1619379994803405900124469809627750985970999431715197623,148457951928,300614889263531903454988079865652624839596413634,14827588903342787,1045270882404120682926790,4377674729290289191532623603213304697550,36696158793412051756081438883673414190600912,38050785728366271037101402263578884196897499,300704310045651759818437364101932021663586685662,1038482426519775446143713,244597423605445758851427121000583959266,69927249525980883532012458185444,1798197318373,1785849221862,142011306744,1051739561584473791107833,14179337922351885,64578777929998067599363836842787,305741993452410899726924217510437196590,37484250259842012524943799266415409,1845984662323,1038482372476579113145140,1845986104117,1857798705974,2579132421682925876076671925186357165898592931615552,42269611266746657269405941041075010,117432079554097222467,1031663868564554741027652,271180036934751020713509114522490377030,69235813992069145159897552589640,36707436011432756142875011244777478044095305,2308641085631612934034811810755975228691277,2472506591202812736598844633292374482522629315072860,99063206749,4391787066999378865508989894490392204130,91502756718602864931140991584341632781963547695409047832997634246808429,30506011840789485154589468643824496,1742373334908651827594289330113335296168818,64987088914085874998857036829555,3070233959825051595828614075252,8451637450203612328686883703,14836409692427128,744510897803251028614988903524469577813473853063636691294114344724626248571,162319967231715586452464183365311038989140243609192038783161217,67237149145334869059041965596307346540899144569734,311059554541992192645243296406311113611,1882544196038066055104978359707292129727715388147799944958007574374439037721220000,5988528111917359960012284048749712886423139520675537585947838829361546440814793648,112159807061185119556529,2504638410930206115896554092266696118506421,4660953671999656235847080507490916541228813968401071864322059653278360095497786392439581091473252605357036538,233962301564917945434110957298710516732,273838817514224541561380520730142053373,1809924846742321793771561774305635486081537607041476960791766707224422805259277068751697552541510037836799]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9304796719196555724030333490284359982859693095413194035068136204934341704512355084385131725917274227980388208202520193296507713735810217365912218645765017823400542985733474119778251997907319241652723898731254359120952420347438191794001288712762208445026798087532692283982298859268852680572931202917066185846045764982891042343985426005593288982338782570413579438770986793593558530194764019568801574413540946502283553427470460194012621819812126989644195791010154381683551688142957675599477216623313489160374856113153484526044570090835402017695482414027888211633244647759429410722140892830643454599824287498116512361680922338607607413514386717266891245819195318607179632340273517721741338481935421843368434871747811216241241552682614495042462439374371031980689216797384995414530121642896900694431378732871168953078509323906125170418409166326417809545298121740012081695298223612920309145470068464639429840082411313657301198273650925021095635044294153711852062402567347803650895174351255207475284864009048949120207107919526416305040920957540509535683685504096882084423633483082761748812998000800090312746009394547354515162907318775985138292839611643835010024981873839185801912913232496530295272169873587807236310694110867972317359352642967865756370261242482727888886020519964119214646081081045165418368792602382727681105862832987912386731006417233715474454588099323162257950680008222270335760041645796527474430722391324914559956820263377948207066460051972674860865569084708813371427465426641077871311523106334282893717067390901156188152211653909215688728848546972213072061661409422165771808928135801338585739649560385225857558095775514683625357628430163757359024995767775837503217501372417041874817476475559701015068094656572074087782335913479045504989758843264570238517582273098467541362839574354754113131845275818547318863849882888547908100685880551981903029050454835922368813779584767505421676236129373762881906413827657709000258090285623415427625929198378520761878404419059411118976363125295472737569742571480430900457709757574877663115614984535251131314792776627789729853908668672381832837096185618861420959732894665431415639506289232641137800440768896177466736529260299043912640448013249352153481721206057499381048558524098907067166735156581799851802046904872427990865246915380901867837440063868106318264489509396350158729015790196045346245633748574376357933271722437454051033004469947845241330260950334806182432261370304343183797142715045089135928391883947181675371679921131579300196217979911537667148111454736350303235891550423255164954101296226261338272280220085592397922984443934777944682440040181528725000290561157369155452925418160848151544857137741918507170967302571999676133346929157098079218061211991834091917876260167483923506892019828022582243974923896551786047054999044737634276991435575777328736664623900330368151176774368266815262435114237282465355590070890644371801036581491399357807000879815607639727926027787868657771138769451527313388531984620719517841019920862208181993161792867959104338637408679913439743843170283337013551738445425260540673161172568635143130111055901278892750510459369372638113116202212959314757724095557601129753326833629099733508907574795250800439578605465671985054903845182886714488534064881074529)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [21238985383766180674540673596277652021847427468197038660967797943961100361548283666074685935444932033929099228758334725264635,2504638410930206115896554092240310257161469,4391785119888056914948629195554268747010,7879807271528807347859330311,779403795308765182658609002671296370255437951417652560665049771428760622355,779403673989005382328854440926159830301278270973784784040879525730854212919,4391781874544064005652832688806975083842,36957490332997275141724112059820146973316422,128386078372599272779,4391781874623292168167097026400519034195,36957490333646312249040965513386459014468952,547384156449872309738145639358895473,4510083166089605104242175311648628249972,4539326181996873253446059066974795830646,4553947689950507328048000944637879620983,4568569197904141402649942822300963411320,4583190705857775477251884699964047201657,15276268031677821,14735224557114752,954805833154606615598468,283144549279841255679351079270186554757,9833197860365142662722582444608522269206364668666198791566,124314375698778887569,2308597880853466532602515460541891543831955,36957532869591214473665751888778700026647970,4338039321449963725856814863779,3961699507091521129016755230118,4337971620718603565688125330855,274454940333379726998607278,37971137029051781328765050830296495,123918058931033347506,303467979844908465599124919,69235813992069145155497090160056,34400759434139228051697736707478969,3644650234838908657026756777402,3723878398533908730527935632827,2069083619378608670623304015164262036444604,36997363477330665144080504037938621,36997413008230420575052420924675518,212686865177129277677183714539995567551,38782482959815263049639250856089025,25962752021862809743218582783792578,3961659608259324778411347678659,2614616411533125878225601500612,4912437462133768681051288769989,4516285764802221305012859180486,321692972949234104031969997296585807303,3307908780684086572792720856520,253902912001965149962775360427838608841,190092179422203101527254319251832903114,2693854246634682870958395889099,3644650234838908665829292250572,3248480404358026903089244673485,3644650234838872628229737813454,3644650234838908665822849799631,332327446071478709594743429250420479440,3723878398533908756916214699473,4674761435005335321266385851858,4120135278462438794664872515027,288462110706147077643479683010251003348,3723878398533908756920509666773,4516285765982939033117443495382,4516266421989107470946063881687,4516285765982812925730270483928,4635142517454610866996138087897,4635142517454610866992379991514,4635142516864261006841076127195,273838817444890227954842297307277170140,4635142517454556817199781778909,3723878398533872701730916668894,4338039321449963725853593114079,3961620920271913868842934474208,3961659608259595000986596677089,3961659605898141536976525071842,4575694797429831507103957063139,4575714140242945341170752361956,4575714142308998702820923479525,3367337155829644687171580990950,27585315112239720600590357585597927,29856974738307892383682901658998248,11107018054345552226680508951688139331301643755,10527187777519456040206032219439163946605876716,36997383284371293782235699459921389,4421071459022238464120538502209183258094,14735242274248175,1762224018928,1774036620785,1810011362802,1810548299251,1834173502964,1869611308533,1894310385142,44947780779418154409083135273932279,44785719597174923942692205560665592,44461379309302662587322272380753401,44785977091124784314196519618745850,45434994447018386152554990564087291,45435113311025921607346067968169468,44461557650050641426996599906440701,352257994907962838021518780606034941438,578212002633638396551788109022762495]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 356809039582606415092545614413377582642053618276590481606871639044272532639169113963373944942957991425120038950678726018008015441716883800126062034793798409934782805792540987472900561964685474866980855709408628072367651828500924308668786423627098806901407548469785904103828108248211285655023770818735692231295186283631839127268266332652212283255840083914910372617614842944115741059191300772682719326454745955814889551072222531156984510483465349416426476348505795318141253860625182029676711514129631674636381374717379793382647327800612993497182477231970653147667350111988727125544362003927873696328654709285868318314940467199861498985945661916742206458953307924981613940074679500116724940163628005885850100336713357780427562089182200576047309262152378636644414704166935072063475157227529608876598562651069899873860603082749688912253054697654616856939750677701266793653976758283141354099978491401409224055017951087285662313848562376403533617287192188618571960557302452692866428855283759306795568372493087846572192599594270352669207266846767095258334269600387459481244677437215448268004369479543190313315970882069860014016085474033766276796242291412563264429056339699131469155016241989402477015037117521245026857623543750496723180552842906431577618027793533797930032019312014015703211582330350309817638311796866443298074256859069442503262644974396038173676210079029458374020552988853883244792112028240697395696814997963736581533825641072915339006068749667443621251561832056054155003256331583626835685509453342622349155573365325478813984785045605122419646294551608475394880326245476679183283931062825535744942608426398546447132842057175736900694330200709847762050644712197744477598051503683063243061291048626424024421253693070772370899494466122826470954189647839644407555979818726711944393591218427096911959135871152845373801451615860172607930006773616016271713770563287304303444144678614919760635297291683730720234699612446706434459288321684843219151407519235332165240054546719111621919558040779637619088080156149327705936408425435400592370523856543654292612252258577534289127848347753629078236151301786769548984054041101352663052188585693168301606887700962507143580731829015037195031642399577785970999408363231292257463411235745998043552122733736487878203288476838858438417809798610358283296584500273113978959240767639530074309556777954884018794059198147218742162966938606266127788569581232843140602094109564730008941510982428041519295703523125603565851751510029034905108797806643556172092204114741534835354002186061224510797152485970782140028825149960259510516904560785623127184383748074186330263233537965106789534770168282105998712853498257584222611665760938605435983334969936170449162676578912750417929159488876683045042576048634987992887017243254076997484068299171239955615936955275928898593851997321664079265080390568921004431973894507808299638574150596061088952437305207480770070187808728727321679907195178828154979370799352041041201236295469161175306688682491600777957919942001613607179742325347477256855755420120527613564763778434073345589226341290358550856085282215861439400827799355197684257190289720278265225490100690575124851135629966828374070080178917815952622200)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [43486734183713736334517103643923968,38803245693227757678421519636638503999542785,2853094192764450890442919110687055995639298,356253467677403672176368504069425141252,146312369669,146312959494,5397653126802873961831221794312,44217990394058842542234905365321226,44218069622222537542325996582737420,44218049870799285927118155486926350,44218168734806821381909232891008528,7883151592712914041070687766,139866052119,139866314264,2836760639152245844196677129530331121489434,42269789607494636109080268566763036,138791327261,138792244766,138790278687,138791982624,138792113697,343618012935360884847644034714212701731,343625801717446971383782336996761867813,145238234663,145239283240,145239807529,145240069674,43893095480028267547037878207059500,43893293574614250444038526504080942,43893650181148394655126076870432304,45515688248320401180953658309940786,45516064608692549449367529447626292,142549751349,142551324214,43080907650892724086363831092516408,43081085991640702926038158618203706,144158791227,144160364092,43567685481380364176538565123380798,5437267208060006130627993769536,44542132587345121000604190248212034,44542568424457712653901311507502660,148459918917,148459853382,44867027501375695995801217406473802,44867086978116139380684467528078924,45029286778204909359192795416761934,140940973647,42594209048568778996280188279068241,142014453330,142011045459,42918648374063510722972253082228309,125503519517135869527,125539552712201344601,126296249811261003355,126332283006326478428,69235813992955435547764557420127,304718471399322379978114015802753807876628780641,124314472455802132066,127989809983096886883,8615846824533484254498002532,123125280256248845926,306680969643900299284082773380407430334061319784,306681002311007523753596387750067996978967582314,124710789224084608621,125539504332078913135,20718701016606833946124345307835436659950225722768987763,125539552713275217525,127125013299914675837,127989761602974455422,8533633080181671171888518784,118296880485785015938,121467801658526996100,119053577583770801798,119089610778836276872,120710959421247788681,36456603330169700518332240666495774925887116,36456607317853687880333414295604730815157902,120674974607915554448,120711007802981029522,2447292253284708053270517670192616173474352549959317,36483881088895393018638883059826694427580055,2463369306589456000296122675194262613427158792640153,3049092192575986951805936803254530428999323,2967424424514961720574726897470906058249886,2989202495997901782236382872346539223783073,351594841540727910089354988549001615012,27422946905149826026989548906583720,304413576891686011279253352534727825067,3961699507091521096030601090733,281815159004980933183323050765439997614,281815159004980933183323050757386933935,2308629782568803804637782431802339120912048,281815159004980932740529128797250000561,281811264752620426047860531181550573234,4892646137836059539611008308915,36186334530543126292342419812619957,25962128096456232452716146101065399,25962752021863695240988312292726457,25962752021863695186934120842270395,25962752021862809743218582783792829,25962752021863695240988311486994111,22554891247293665041364514097960641,38620203875945421084130078857467587,28234342353513698030934110197618373,28234342353514140914921465812195015,28234332417352386618296923287557833,26773998937976215624573411356120778,212686864880023669134136164101726901963,40729594281769365617581106337093325,281815078043705991434781679190300432081,3005520094411442905564027346306787143685843,2983742022928502843902371371431153978152661,3016409130152912936394855333744603726452439,364227457022721123926483309947287574232,366887292624202845604939561667837630170,3049097510705073143356518418895975847991006,2967408469316297797656129390274429104002785,362234994638955640049776236956856424164,343619473387689757902320179812118107879,3054520755248058044302753289776961766135530,356911753345538916631358250414921553645,2989207814126987973786964487987984642774768,367550527012183413608742827597988435698,348937034487164901942389065456498054901,1366734175297402195261932015607700364072695,4516284557057119418480484128505,212681753306747125441132805437084669692,10750206116544714448488429659591839153550268159,10750244229500660261384961928487635270782686976,9278111914186125189591546844328878103845934849,281811994919366157507995793282596869896,953446737728004144232114853186365958162837990333112469881782588983748992066402174530166298389,199138920914074981077034114235669564068797784889110,5027127198376538743491293420071306101114084260039956993820,80553507817294375689527565676263835870698175735416728036218653,164259753419671069405230984811251678990958349322576612923167,1323520501905384282896129816605029396532633093859616625988310821,528804409451703547040136027015583531,2381541227160701566647584386968103480880569019111214,271180036964486970131713954655714940719,1051738321682768973371191,3060266629551502294751243911869953183558701873013884552803284504647484,1200322533848503397653905543565075848527577961305216836,314843668570594936916518883328865733766395893578,568949567110239497726448377653204811,37676208563914238616042462607771064349071180,568949567110239348999574283369944909,565379863012743101186143503030163278,567164715056655078543100153860986704,7879802549162324478214117201,121467608145554380626,8151546701669182551683340116,8337787474496935696628675268062575897940900974667487090519,308777484748378737819336440448034902789036447576,8615847119681389467405227867,291121621600943313329662244648699139934,32453915548341664379848678221158239,2463651767751917338978543133861146590904469015336806,37676166691284854024909020172419562482014058,36711272118320581805234073728503995969935216,64551319513147369593760334845809,7965365632176601307259180915,294727530659368134573613321104687364525334304629,294727666776302586936353454073241758413459920758,2308641084900990619114897015945594576050040,1051739150345117590460282,69917401535974198637174082312062,536331471165347983835383557687187328,34482433784306040738740224748033921,104664517549140846507665607831056818354871584518591917190354832,11944411821604615446931875234133318027306270325788955435170274449185854880713898288888168764177280750137514449773138425036653882638255544063342606178165299186,212686864563100137416446630164515297268,583302498669653568767612955267848693840378817321653189315117854241384943091068963305741555930438860307450502473595967631005695]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6075496412853266648218808900976213290174693374535796617434451839467644863256302146389648984466540994881021423481386233132658734326007054987353080979038825909516510521412538334528714673657641333025520435263860034573764242415011625742984647131828795340835999647887121983792067235365394929179251740229450300667922027102886149707051220909150623366556740600166922618193710305135166455665712276634611923977808013422608357314790414454720525124802432944678617591358816599325376537495501577982685175468450452672428620029757243486429961217403465825747080783933589165744469732569389295078444634254686705379339783983150460187277251362094438004408873375375309439784385125310476480610953403704654066787674793465328301106308490439811519417433303218991103606218501409734777084630972690707722989134967061981569153149960150814088916726847652710423951500575689554560067238341341619321616880349271908929231628785450234673970372982209986284966230055600136069479928477112649148898884404979991475612850338077126005598788409170718040954713017235249140741208556975090117982115333100875834442665246104550471744614530528497176641819297770260085445638372394525383024063825158100604859678641977908324512169794798374414228232259015279893673553706528031107384730168404296683939814574838975027234783767665888354621511606742903934617087528920968690182003602541510811142192696757382457616131299687113653689639054627366296518171880609163925012223977566582064062647978936018181627806429723958905811590808395098707588918726129685732868287059103489011121074034869149919461079292110219201303401315822371715264979572560068867759960775998931078619806139415166019392037580216684266984377175847283449398389908597303866694073222815548942719348541192419772496244015323111949950289523598467989861689772726249841822560459095068219968437786359571225280150293331786803933412925374973353520714344856854232182416162296498488233436620620459107691824777751825919702344672774510572897792519652973955926266354812253243125102481711900133861923464007077460333192415013458837284820365800585845114494311249455788686892328450058695891510770592382158964978110125672940326944960408514203148835442653870570029397515327025428430425688605364422958101188175908273504929357373266721095656778985165688316361089654772239913712546675969537944030662513844180753791776744026548128186149457423186832578895784439641813667425179550425833627645535013567365074313358250120013467214268962793285364934182761059509280795032289979567377349799927978965101641161639296631302235936548550395885330644970117257056601998152000589124071707083887720940251918205357403636628190743680365196683170318070082532626600988822163941859407087886007366353214470398853242066452475857594630129436500183589488987506850184003069487514605014637052534822652632453092648529928287416078553583711161762471359885093293415248141413042661528288197251804527693921264088148809871205965754495742534094635324168555988404220529710839946943307157662545164671244474620677155588302488530288470786855953704311012706590465848197815676517921318426157495308421710101009093679479772436442970820056636926345981129679695999514252119960131492523463256480385279952649547415162908826274976920279411444008180394265661423742667565212109505196652673776771993495559461231288375561844732052749998568921998763294947391199050163254680182825014663929381837643522419518844794954043869410408330796590454111927405035570861094898815968352236259416374417832277057229326441478744549579058114188331070015750210154935836883386645647096835738730)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [233962301564954213651421278132505647203,1017796322570415821774348220733730021187127873902844012,33102714905885143372003351259256941,20581008925592790098432349174292162950700311183783729264,20693874127868398341177833159167364500401844236783781863448975074281183081507413318822696692960488565573675637603962616738829148514410529709726043,20581015502350256088817641098981875265951014718755936604,300739710484288531277291737538220368965737847137,578198801471991740116335167114910051,2529137504543194253900765099581183598892506882873706,40242687687381390667784776989448556,294729615913700310101699999030344873209300621679,212686864563100137711684613937781184880,317876188718921790901629088863432749535462857073,44217574414771062262949809348254067,2308629782568823617723482925987616550820212,8424816769656296485252340085,568949567110239349576035035673368950,388383271351148947654082749590533698475403208911329331158136494465,658560318515705160008296009703722559315198462221195651,13756386444981818140119950834113313779270336821456220363143,4599141441807194467726730384687411337608,1404067682865635232410713504597366716720362813429361222193617291,22068053988433535958433386604140940,8369199393371902084001929613,2529138307680374873697477509778759247929756597983630,308777484748378656659952406049735256156385843599,529029348126754341461529853155187088,528967173823801500350312576574396818,124710547331526498708,1431544322677115259008456961412801578981584942654163607534541211,11503772783651721568368984636213019549090351500670175076025033431458,5709426375457708534737918261311408079726877095,6447102478173005367281075656265844211406556295871535797152287333998366434630058,303747420935432045086235867252012620203,1916619180667096994185319697409893800614316,104664517549140846418391837670790804309001346279196181135694253,508483306337283484641688057253082170585844537673288492989361626456375014420578738550580871730209742756288,2532103471449571842152537291445150277216094035685932717641170847739948521727962817209253198080215451110151198228965595600,21332300052440252241552830420122078134414242550391871956,212686864563096509901100008930368526805,69909257002875335211928843459032,35992595757355259388912373816960181220776409,35988392737945799721885320467704800186833371,8507248038050211569595914719,8507248038050141200851737057,1051739150345126180395491,6447142319150858910806483979152227451935440191783940480180316655767407848167920,29856974723800044138110248872810993,37484279947431151083997409745246709,721433389987074023744470545117854133403054332106250742,4646863663891627601493957872295406803447,124710595710038120953,1355013947359138154844214482900334345500492785609457907446684159]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 33434882137330156294711986519082213475803170810281750340669281891307845424274922225197188723965368914440285007313182275671732948577528614814414669409407542040674846197021952227489293511637689421536000224436343186545954372951260617241648941852702989729143279384704680127893663215259644101564739780125845974876096347566383371028198455615655283278083465260649350269419258200952962907024383846026972072507435547668718089066898351295627835450386196070626499240325459873369641349931733787098796991627806948234831083062383337059784860674327676660227777362279908136171804857392118324467114396072927000463305116625342923556643008655797248397534764189430613339123454998530319713424904921530429998600672187126021948955831163625842578722986306090788716719948513190276772678238394880012510629353006933550789317700636289932330124114251065486982222547114498430892097114283175169636692597750876201568342612539723091850389075993058196926773000556317997921110287763403120660466817409227958746558033398553584451526879488925802696251127985079786480837735055444733340463009623212212385089982064978735933409745498963563897533765544440963666410022025237686729299200490981485793334722959505589270469327743581646287780638302032734521575187133133340240573456554348550291330353801078318664168957122061751588144981384253091534700057341633209548548468123000945486207163909385727729822205767371839483631321270096670933583429722338808375002359381786204354418130867969927243446265567526883366646489178199412389599830220054893168802145001841769417049311915279074959207711646154836163727990924214993781536499286381876286115296325682579513655451834173184976381778404593656090618417764961124928282388576946282565434385565813376640550034136444292386986044586055788754331939185776009643319264080482285560233179906789958521924426533852627774065944955629431169415140181858188420866951682923248380683564389243048227318104142161605851764411099810820486970143998705218752111875087054229487867763614880243031754903155542321361646256588330812502059273633646390809851204225211328357922524406369699474007530662560859566433519619224285499947779764916407664463366869654477605709981723395776389169324613061609889935098122206817284109059834311054812470111683394087460445677900498992879687124967624737520337017176294435255654153621455625612786957816985315900339123855124409208058508269011206627665740024224662705452275540930444217839003424200559294273552109197864619394922444934194264665427142260606211625400876438312170203755509044183145259186015913378672029943433030023337610442181194355214277909850856096181499054503083273049470550050678131170590459366627489709166471245656032435274577026016415686785394519201708423872209513262863299593450291520675514232343846599529044773834473414525392063661457512522702720357156415404760819493665134996908135686463679936004511542925593837045417889641601497735286909969241036425302058728581946794077494372142139302962409817782018442961605079705788873971861992)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69243879716546714565540570274310,578212200710090492046454340799437558,169926587499437199613244110267759900422055100655035553038419027839947615209511438206562202428935160483012787451782426191393299203,558077341935084575716324449880415006,764470114718925417639049411465877932136361441909352952699122066127201606441,4646878104967265401483299722738322447147,5709426375457708534737918261311408079727106866,62070716105625425371299811676401632151592350790196349241865432917037965617592816548141139512996764468,68560266232704719419555097451332,1425322149365598275022918134759812783466750711844613986664737765264811347497288481600058590232312382102609855196887229082967451212756,38390558574316988775980904302206509005239827026746310672949521633654336637067977327210047125763742131646247212180947782803500572974078,37484279947431151083997409745345535]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 21681608299456530702575275589739133708588606058006185659244902731419187098074461083790921588392764510792649162991398451190057342949881484337830052032586332360905553413407175921497150218095600116083853452128518711964263264210797307190754497267847840414546435497466756425262820275579045159293712996577261745599006065281055600043538049743395247363872899238231965418597076478512620063309648729017550076845162566958105841680690890344348911347869383736222668582040821070169261439577761193872554774502314471404533832815857796219336526309620898702772809309556342215064742195564257005030289800310367069058751394378348970038564157858933485609707453717255593858733707670379347724669891458703177448911270818480661437572917337385917622919031348026143345421012206332925550459302748400433029103081219478525398900085180614166381926533071380568283143408862584684819996449416812818280548568563424633335424542261647501588202208519331024847706517356048816619555478425069131150837321458149663129415735474917860886523595066135935745919078756607675426635209932185463064271757804789798058071191230046052845849982106343435122341357003575231211525860873340344676080359482999910916171999722318765235598471319889181868223038991697610907940114692222018260048416058411339657964837204531711317858174011057168833795233635727263119264562767700803379606524876148868710810235359205399706139500699446096732485700842361764451958516596732599610173118975887118081734552080480558243861174528703056764178088214494590360130815452885790135002348272047928736309515755482435133988560900689387094262550972494055101999200422202470069560216791465235284133463724163892385975855171301358473494517464256687890923533294096141120479845187261160937440360925166122474922608046336801001850891553735912234486731720367850998405776566756082924644006330079187677028188692835487978202487301481461607413615612827801564918184322948197272360559352573005176817250720452844754151220585316423548977650445793712879759361773057758437602457726758243280864187250636370906719024553026957515060656633252700410033201821800801905212754913960451859950126012411946224238443764064380417297950787845488220267736299691059775078828628208265135652402836459599670907533468772073308361112621497912199517170247526010002457213458845536288515049160658654019949651925571119466126513515543426836531646251642637079204039157505766492495810370877331082439211356256229740113756180294402324525255736387183475431276848882792502564013485121795309428716740234809457818505580688309717476485645108420901145881345727103077847268311594410084433497506965225576844084874296943895828257264968408495851827966127526171645496582015801604995484158510904189462859543037967094041909175424260813620361916085457989125018726504658574488119564093669846958571019592472911159705326964930883203422395523011174172636166294296587912477547506726942125938524706765)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [7871567611459873001557228242113806001822019005800850103304,20721069747036223332440295699380724461462942212783184941,30506011845625926320801134388354094,22068054025910384210657657361931322,28559851377683448706738260313906239,364890610667323539171432352405479234624,8315993670584956700441746501,233962301564954213651349202958898175048,233962301564917945138746883735559314505,38803245693227757678420338756772017273740362,2579199332930313723220122694650133339585197314055291,613662988083073577086339528817298108046023111469800584,27098418445551757512288463173426494,266525142801093893509466749988326612349,21238955100858185813172431808111262072123494269565354790225427613824366142988269063962873913030032236455863975047278387895687,134470283181817740531354526329401211419010888310155,233962301564946960096539601573296217484,29856974740725743986883362989514125,6969751784849559591374207327059722608523394652138310448315868593560978,5199502925362045989410672745875,3010973917283806526702001174638876670991764,13560227015750984366250082414638074203767138213816719285653,24309189865680230929183419113632514297436151190,64551319513147369593760334847383,7880733741073656191928868248,985574056089770304439594279225908591336859,536106195751264281188677644730867103,22068222385755726752126079846456736,2463369306513232750105832442453505226757634267389345,281811021314183953288591506789241200034,34400759436557670040780546606636453,8151539913789796376506342823,36707063115356602951859854686460380541197736,36707063115356602951859854686460380541197737,359572968685790736892893469039371951531,366887292782708737477606301156369898925,2967429076082324603288062675563905038327214,1416320135957923874433667121399279982285099933239199321925310094521861295224669187889581078954058977868140401293645698153996710775308963643844704451272186,302790669853554606822481183407379180788742462974,749590583038794669564967817569452906684488243684551513802770974592605462015]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7736002561561596752032030268991844614873135501914386861754348464823323832418419833302118905231208561728053072019612289905218185162445488046252295050252308847183999756091233806292652710877395842954293786957029747379528664673692115686861852648802755975335695625474995548424820047538594461599462074673876833762646686811235971245091428935863864403941141712926920511175563865897082863371799118754497655602448915367733654565656714220843434128834952931794071151158047639284321077148812418237899754126534294125429832815395759584547371667026251910467809083522690138318518603433210258171299853549748858888875298990659272391708148950994818208995985470606270622694741739278814259092895613280683943241443806351970470602918095672599684902099000834685097285685204132148974032991072906530407932511954939903646644679393968282508953351789558669786417016760013339227219152197380403530615121380833222109501496191659521772195658106954051510876523574652031589373029385988776923997552163617741634000564267627474028499771248667949988457105813345458297211238192726896095125201103888881668640451812594909517540964626511193991447257742882683327604168886661651328573797792618483200960004176667768372828254877473124479528669006304154554989084411599913874106955845324445646741031940606074135999270838027545874064697182082143594830739179471617467850218856333780742135010907218630981471928059038132319242856326040369918140993996673197876426595529838532099084914053228490464871155096102027425137050644557927808965679434377480639464314608161839132337527078919577265930769846016390166084252570009280658241682699857322848219471192045480025968805993340992037993707020141795480527938702896898001663650284552120535821625222676633795293909181126706465581412436320399343242229025608855620424688305807949475046904893694372472571757027797011319085970456720839861046618702496448034355206347789770718182521405293122735243670697959583277495291706849145856060056553087946592131476797776511991985565012974614392614658365596137861794807992435062474832745650293060908299727991810118505235450486637345758406236388559566222466905225230919349645584502177527389743042040175463046605846720830721515663093575097556537224993933449576905818292611607016561516166427915908995421097527725446692125026818413410346917999636416477798693143505642795104145895936337927254124328517371208338732288738537237142836347574732941167145024690669923143853542402648278797113981399677048095140408561117486354448249455729922905075996903373079050252371019215068798878023735280213388103671939088560710586084146250349914476203754120401505877622138120438754259328765997504705066793009046417054406896065397865469660911375978232508373030623870397164475760387958971796943407944949986036530058740129252921909898984107798451137422476311735054635846780355873112999254059608176033220732937104607278388242629579326271978610878417484313076364315539844572474232681424246106757532640201647410395956352473807694886122851441666646980505331740193012337245199149238434053026090255069558146599480)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [757343214718162339792506092133307110483648857649290757,2603973855186771133314031906075828287262720789585420,8615837084598530557101809339,9144400001793235046122191244657970749312868031,111292573170038875454069708935049255253302957322112254737587907,302790409756201349773060059964313515115591868102,314486245036143835392665107120020447311404663454117732413941317724392921009739465672618503375238175980791913542159148747056435473986723532,2529435344557651205417638598729455035971168517594831,87863363079829078194090757568689190686260791954784183690430398345617106,36997383284371293782235707244551891,4331966777151479587148907540714623180502,305741019896759596738906630199072661212,20721134342739961807856332660203071829789325905876852445,123125231877737225950,658573107011887293368511523666604914882548658544058080,2521395088601176248318687021396449200154801662074601,212686864563100137711684613937781186282,2603971892721193662619195489618246521875041853906678,362235156680357439315000180267274346231,11579178916043575896161063061626552338537225795827812801963113357054,112499027213612539148865537311619870253998108058247081351618303,8369199392813455730207989505,94768242448,706465055102214951428311051627794108202675912525586268,8369186406864074192477593439,4763390399123174770576069977273562790946231206347486393440756174134615460836204680217993794306885240484975400755920018008021507953,22068222385755726734111681336975218,21128776455212704648241279688700707174209080691231530869,314450028420536296622176235305664373498599673220767369351092508812135322154694437024021424321235581858519548396587326975649210893701586891,11579178911629318217589625403951391943688955577888973082764911058898,778631462026041417808696307361150450719687060053542320469377058675190623326685419516859938034774414374981779408558715510452008564856569051883990584233114996700192767]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 535576726006306340475323589537821671293094928662737224832549563854616961198826439173194358086302582817412043043327415069242818485158401080261237743802894772091994909411350471320922195163189359033666850509224239165388544895636875893015422635439639814993842583829432486368579753926699110364332951253909066418648589940955068632145942818391632747720965428541539169177201741766023928886415315206315998297092433984375102398031198341149506284729349385512932903605486263583435566109114631464798050916038225299198619702956307179061338986335415147889472146807850240480545269110319509386345710572190280033407695209929014647644331851318891406913249780042153167862233156625390871988804550869679136815410660562528680630181558463844343537356674042857654540791289365321855812484015939953318587724591133987473860550395871138940660186976610571691143866651339443854854515008129368496833570743938809085291601415673157471922721480040103474096814084495073898438681751975637708165895020774918108029079430070030366353790714577093241616350062001182724503688863365470828452766887148786273073502904631522136380491088628026385640545199558575959024118465808297399968601902254267142682002281288123963618600114195352007046147657533786468625612712300797152319975115526162338071478763887096026271780525663103904164731619680259027861516607593715615363373182461917584030873081775144520989465739358356116631214307420392765445545016417341394393781354019242712671061125922371209695208297525057037983824205107041120430380218658222886813132574411714137883668921498794730247168549312729761119764014737707964550424267984107166263277558617787139926743014590648631103613035961854714515631488501217659421233904138030105551152419254547940125172612147367196958253705632866907396782535459066186586256683909157616387038934283887724946077394406287863279917744246356665947040753088661626644791910793484848861004953256088281003076743728109960848934187661914617420263953217952936751670115790609797687813881264636234129678871893014466710482225169002872957533842927967254360138481819858893827174518122030618772722159808732196862478264091950697985627955187929488578786875549729930881324715778291324582488665694668825917073709429114271284128095748347148623519535836776708998407159509826310423800764925276783316012846893276066643257231779678719661060172270308046211185472071768567043503970910356635216100775644120086665947875234133430836758705559323050251739527523332757204328069309536672854126683163368248149156677664423696188682068239502550961132869335924066069305513381366256615391285188849127099025361082930266960919180695791316579392174162328301571165364682294042240460242956152704536099378383903160580869902093661400180215323619537099468451481846461274034122065765671557126117445061911636863545682078817072026125947333019933594704373411461529051912661340510108086716206663121379491710486938283536365792849159502060255010709291613892659605)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38385013234928747146261747473835983093090751902957303503765992396453708191181001292074773337049339473957733092781174718278609481605228,127160998114320785517,8451637450203753070739136622,22068054008985422736050649892790383,25842955974176388061024474089941767730699593008800218744129509112960360571,5496745160676468170803675406580,271177359656683338692977124710313369845,22068044119972218018168023154041080,2983751327930131449624931206044335214076292,302790409756199321462746027604720534849541218703,171016477228976841759180617838366397257465014100370,1272183841727730721922875858536408012469840955954569621,302790409756199321462746027604720534849541218713,212681753306744706851605794430038614429,5729406675350490024158196023329997044299076173448973131748040270815647,50956115426719414766926802960424870823369547724704499546839402837329014948444086699,2463369306545899857330242542199544106758859063927212,960866083157786908860118726081225886270143510274711983,22149659016376295703516499542024625,395699163584813780756534679363022050802901867228930650886557294211512493793909837767099,3241577686449367679259173661438700964543116383223420421502962104236529376866537493028250051,1782070605671384283737543426035416886789950427101496558553202993198556201649288991514784828169618825668,3010979238090596686882192772780941244441029,111085526832618237363735417769863255645050247288905900257190344,3049090863185741794790090728813299284124105,1676255429109109260498482363024176711849967727086379468,212681753306747125441132801035548467661,52253071959611090421688169943423696499520222680052696155847583859817047045510630618972015853386402922573252542953031100077555238247157134663080690072073372137799095054082545,29572954590928136824347035207252727023593498897687487138841607819752598361338904403635150964672169642642540479827759140603876893889892756542764006878864927556795345355498512101928968703]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21118792153096893194890709319847008114847622106471984430716608544711902292535398760455457856906939606404521942459259856077698435844281172300599378726529390648698542429183589096124953396394215634218877708007947532582336075749578987033094747221383175557296355974208336944223675668373721454427593996061159553810766685233433110763130799962739735473090795117877880008521786760322652908475444488771313051824563424365890004917759348026673279359011773238247445733826701334447972720628987741352422129736781810877516667849216878800707028736259826517117566843852354600032931921811683209072088440247621677509994655986706361443225454524081243726193913824470791538863047534017509356524927253588151194873394355315114030718388417089277728648118548931953506855652547803764278363291382116736269152974981205184920455735817387599703092958580897211469670052797228536129330360183069406078467064169194334478410918890196716807366622713199455698064913046630600496446143762968569478765363788101594220075309671643563270952202283855389537740156268161211797349882537621671410435616775314381043602694684407956380370722941655886879050671486740488608679499926215091636021232666569499091686574675047783714489603780225464776319307762444423744019092821607077959068763431652997875746810954113352244615415827340986349162252482958593563544771648057348327640208586238856988875175407473587091581798503978880320881370174022894968225304406967555701731472982998454165512276916709994474180019161526219083439735882147014087827614104114524927059919932106687718295116467973392071788834154796689725447221473924185407108013381473851325213390423981165937478353967379358472496948431928972044916220548545131393939816340027014534808362096577386955533334358019466272442797209933102892300417870899857298615720203026380590284688907528055996808840658156974457635554249015554236245065521352441559928876178047924603211099955804589879101252679354776317534506098278971121217894240268120409960475226895916929570235089066822680989537290178362452989630310455958796695337062064477678706688550506136390034278425689774322234082081403255006707961451237251338322037222950377892573727122232810478498137218647709636223160731456359127016789452922631405822981310793131083933744102086532995705569940223695020822785997436953841399377758280335715271164056260261703568812436979424669821799382784776856327077100995004255357089805904632275167750593253848669803858822704297978606227040202048574267929853298013428676692364845949370941286232680438058528493717638599453727042913820816367480849427832602600559322549149758150304270591345981717926870920046579277629292520217120042230943527666427671382820582747446554938771680941626470705066361485209572725560131277415585386146879395515004020605183770759862561015282376094428633966909738754351018692255516808383570674857038093452354317881496558362949847155487020503404280836)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [306806014093868873568729236397474122205207634536,21726775358960728931674254136240186708215386454983601328682622966403007483125904281356679921819003766814459778524240269505451871417339653774222004,1734287798001093741858814172116159785272408485496906471859633624822061648523305660,32453915545923812704590622852653757,32453915510864815857366645963203262,1843318932558090040698269183703531774531646547325645576569490073977554196351367308047000256443188355803,95047635384461823011722043871255770028597388673262013124995770116555364188610651632983526612879610473701205622204715686949385142961949954906908071113922967610095,233962301564917945138728864939003323129,29856974723800339592255804840256256,1660180858679884091884621712485969121062232947451585202585484956527834661973500825,284698605165968437104296819238353380620543142011862393266240594846,74910434220073885225934301346853932751276954035114,172477532835062244841323091621024278457308290491320,177985746171062086394983426030803934275894109857028798458250524874032333667636089295977576446597405823975162716839935013040217974815233912768366224355,6447142100718721774919673182849882087545944615247124488022254918090816568140781,37451935259847126972841666473767798076548078,24345863155289258016608240412692165088216029542978991183201543749701843250654701954039,1417893019356705488810982111015670725495883381155507859803775997,10190609869309463797464854402056608347599395848978971777718215310534096891082840639439612416296214424033578264247589324212170359278707688868141605887]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 15640456703360393202952583070488662662644079149735613868524849368719469686000833490316836881216491417543295408740681303793764482493763850615527519890853554917140741869178274421334120503208054844789845916397565884951403146872627937793595057679969039227471492891437046527933679554737725919875450891209961946642339189344780282886676645075823438357557955414782906530484253960371934540230029239425671170312562050452587313203814824602108217720896606279822776103137270359563776221368868559504802063060286886108185999903056846042689517659397995923974152059932100315106673970452262472421138624105005206318580768380490581072446169285380777387696875081129203569890095909250601244119917485550671251889779996571713995103776223642067509126293049462373886107131517764166017479656825534620497726715747329996071919629828334510013159267656034006115288946990529147824029173089947469256566118560655770172546211825565507199647693643675466609827570516981976985604585159451510637840221530197538058902601153895287642933572216030431157892257891780572850648364306866196155054398378542838195597873324116733682486707356369473783611515616254888072183501760013223829811212212105986171603199055491125296757283008720201061757802863505094937384500924800219326454250904038805970567998931631935629905305545943086721121496243635124802636935540360156460055490243843984163454969219547980133975794937903275249168677640472622558211414738766886951899792386857641308357942874354388352763662899447917140426717939752707783777886287615225512144282870699413849044653900861947177869583524544095869563246656160324921786599680120511193159301383961519579333633760803938799296505559133407034224883110960150233578913458998330354378740026250918506144423547327687826691524106013399797752354873921795541954069045644375791701815701890300640652630020035313944034002034336499206812893229268002090705341473903062432847815977333888293010841942446733200154321871595124541109821465134072730232268445742590262222414793831131656359183690619593025840405724846342994185044101608271232306585462548839247054211746000748936211297854142815843517094273773466056662647481460790351876067199327419631918341205595958921812592609798780882988614687631945145618549707306725540762019458641186441902445620948549261502879396170273107641172599899326604739576156042811423669289015740141685186281421881435982042466601106908297238131129900054104085808108446672464583230552662261834111859985700581730668699963808865639618537633925548961275895981997899061223247693889398459102228224525640023619662930458765895836593826716362745780287272657444480755308899591839605042922199506116330362890897072593336118859331495205863238693733669122388035928103003602867874080779307533805240600113139015269495297366387220152727643094136691328104110908568145222599146572038647626771352836820672124786920555443302823395115542344577055038347807537905913)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [9833215819299001724662858401017272291538630223804027380797,372865897680736330224403075437774971967,528804429267223776993679060678845504,308768962809821606156657475602095009107030418500,278528698444983048936386164960526919634233674670891431992698334159713117064290500365526182,2652194257685635855917267350615257166530198541868115396567702902486759449497571194495140252519631287447415800172812511593935079993765924021440,22068044119972218288386199819527361,21104847396446830244195215345443005979959251022699565964602807020731036787840001916152049646393815217993202680911729588076312784358627782504326436,37971137020589743637643367998432549,172870731302553859468451905788188717747852738941681336833310971049578202728510248069857253500586509800665373309347949647944643670201668104327486612903,172870731302553859468451905788188717747852738941681336833310971049578202728510248069857253500586509800665373298455590106278787109163677205947125704155,8369199393371902084001932764,588988066280607997253295952343589670212405821682956493381718690221732391035300303436477437827162704538812822812576793468446207]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 442493078805353541927057828690075519879311294046023976741310893417345934377066402748953781123080547528997210736601243439168096708631763295164735814640376113059794562501752695592983148356120600084400001306705614210774936541044320586171992383426437752276979202848267449707598482054186239312388016879806579324004042490461734716543468667822797877905877411294490134470440668951370366297585404082156179334363131270965842367270383239296734796363047146262358619266752833908736609492308620226593341136876020791165576565100185076719916925915294448517206137045620669770155024759730839811625826731685112000187941562434825860895250424143758360072952935215639973613093118351094439811379616273264884168779020659467158221935276535041935443784277696181139769603922943285631861271351224337914323803486689709155105726470184931344309909147755888627904759621777847837508078107449433019177568439928145187357315606137896122576142808536295345654764594429009308495679788917247948469160120790583404950350494189600823530457196155134120265737182987087450244995244024953004418106799568247555133928803854866197084335698908079900183878285340254078973492543405008468367846570815979814700476054393558495631687058176270113632379144178323059144440640538276003717046352364909802287174914078940103591041585353148376146152829365369075236603248045682723195752134763461892330353338428701893291980735138382825402206025615851585270760230420585325575967388469388706595437785101918080128233258168349987610898087633713206913719710431635770042088482234219957887299647243681652007946259195449046827141725152150783403746233536547195941023904363136804109161975386617892451211144085379654882994023665473766546333000455070108468914449958583991945799491966362559504810451678060355682762819934982600005440106462152797099778942283030488069050033224594755345499259400317046982738085275361554409830729281907666119623194977731811740386622713079207367609203073370699342817660047672364687104990247838848563145045287918749228684166140473730130599483237709430327832542435645669192375939965614292314794968413891430283300195003894907102715796277314611759716043019719390943121938198612319765508624910404607294641466255014457573738004101969555700216579128384034669982866258856854703402825506147269217906901251132127555518010065982249097180404330132746618942102696781034009048912465125732795090954550699322059067629703674569293540885426152618646934360580197500881573413586158212656247098805883424372073402294573928580062984556389312123445455743674723265243908513663596429766261812478990265427397485671485987712196379757547648655075319990966026956105985483209032891063511453293114141210905647703286362737749551269925047106917309231691456824522537920366609548627809951555068453001495463656212419979913930811222149657816652000079393212605)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [80390663881311664796666471794736194827880965711672,120309333018770788673439553267944400740,2463369306513232750105832442453505226757634267391845,109484816913102359272953600990906628200285717767306095311562602,38385013234928747146261747473835983093090780422456954266490784767106362567711453529365854519723071332899761069219783341481498463283054,2652194257685633823748516681200384864017171347636980173505506141877231460721948870535850012728392954708985819642819467833532033223348583507838,38389373962516880113234875752233358135071466280312294374827995285525826612200252265600739521988489739324012022581144503782699515881351,308768962958695141654769240839640405331096479624,578199712603116866558250497722918794,38385013234928747146261747473835983093090751902958092735240065238254764241462263013914937718097383577812190081855028593912331179763668,2814898161285816289026058168223756855519189,20317609429012217452704237253378580457628047432059299799,314450028420536296622176235305664373498599873469551986936412733345420275550207993169147848490414962827331878764241032765939895433859016671,35977482434556397132400526019354019118557152,314450028420536296622176235305664373498599506346780188029992321701064527658438295829308068440720128179555534320225664218345360237250324454,8853868899263242814575470195588525459221639815766357827994262224887004993130681049597056478280517748900464335917247607156934688583790616680652596429517657549799446000320058118632094210089326590971666516518904,1416158604200936323731646512032221635298633007103097867736598283831785843799333063125264433634519327416333958552861598590200005036954349722694889613928447]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 62353268372734412375093114209503141692107252445262605166794898189614810780719393049764926571605649672145660971900740138886296459829405695500515573915701030617999481441046336188842678337652427122728242436789869637879222247886282539988873422841519983695380180425323392330298882015024512094796824458511802800255700346537892572229107726407386250859864898757948697369316197196441829269887643355831817634797493693421539360642257463653501273762026519328597739615299107724998551853014970874746240884250732960749468176678410525959226002004501115487814397335513767138542794835762514084905536034265877028949050870455959313237543347533340605752346196752660116194663479437613579756464676069281291550922881547376398478134723249269299388415362085189082504090619585685258529524429458359188996266722844794825492364602340042748320154088175601863711589564382150964727892959164552048639101515844473196373342957661967243919328111742915221060039654775803601865738269364781120445629605875262782809711547541278207606099226368434468755994971572077943511722393864375277094149188775965377746777271525853939829415071311369212491635752815849126486050499336750003029963750535952746021770282337086390521349880530857308268343093683443141436303491904661471576709992248043531030426860406784495637331451079434084390986790786007717028430714164227800856616329090758288788342855558026842647528371463123756454975098291979910276169335746213009977120930270389703294282655675186525486207186983054824870493855443541135470372378025649246883281482029510545006045977619398990738100122841860847251404312517932375245518654043555816392535768673894527013006795979642410589248384327989267952570467125852439214568843796994503158940908329077465555800945319501517755312259607029886879338816513723436361557118883273571920966190872454231645179152693573300564457032047501822175230137310243769769429093104964894814398289745292266974178000280698063177658880745997481190851550483124522514684763110063237567736366641489676171129799626502380044324688223981512334229081457402651639078067594289184309286201778695009789137893101902137733106801328090298195645645358627911002068235665070163723409222462588681495256687870063706928746440738055827257244302111382251015897895165272875509166898599349900994562097427583919540959375475155563135211308758380220390115769419646907585543518977612465127618456401405008829515317681909737905390131637066662899014380499251356990262154960513010956899829736883354576665543819371925250630327204113164921512908551585042484604700888798610721426987061072953856792512891628154171299575310155732072621674488977360585719235128974002406726184395030369555200013030225261387775200636514788364522731214417534260351779217852245315338799956089848261505866257634525007775640644640584351346501847136910151662115093260376128502570424768111306010060591979250813144040246448522771562617148161)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2510084923373220425679951425082609582057594,4762839590477086539824905506322203040556820720706930708054324060791980295973000312377859931405300651557331253198172947145182783613,24309140885626566414948164072607541318466513076,1682913229654992525850059404284285627398612151663172207825237865235684640589787050754594585486893516822960783705685634490491199219015995608901820,4823762508560795850704314021110503219554812924685487168258689749733277259927831523747361463985216728962079787220862566281720735933,39017181925188353464346783694014287964400473790075701308958298822968942926549555506096546773212142258377373620802290204587696435865790,96612961434177275798769994884265985234958620087273673931262990225189116587878971919695902741278168780213292101167336929817408877735913824764130784694354105706688,2592645886335227760397025367201081795913512484077802098416189894265669695188997688472030506961672647472801517133124184264,571981269641648935470905117300255063527687805179807211752319794310989961552910363665457997558944594655900730275981099683391691,575617077469995302765140651494435304246744030936110758458385362684999193404710076067496538216363028722562481942118728154065100,13612473058199125773776815936800991302146414267070565433748818297847191494274468031485377054226711214448504363706110569925110887211220066793915787471,165362955629878604002873106333424352562295722516100864387282,2463368503615610914025252852891290871146131002337495,35536663516926800193920150494357721,4391781955832158745288043059783068133595,300738741176666288055924442641004359240850188508,1312281020086024711741026721550462616873181,3307912407904249249048401258718,9813313462074177831624325170201833363219523807,32453915548341516769867291525785824,850799778424018504806421792853970044975856381442607846683388192993,126764632968600561890,37159860460410890048736981510367459,219332599299928963838092604476573722852,2923821083407060863884229837505932233386213,1017796328190263517451947214265233930009062609401260263,24621389435347596529836554104179475899935205609,32453915541088109462127916481751274,323717222156660531915308314163212153944507574091914646059241932184823851095027218013690597265414526710506076573420188772311713803965409517,39143768241799899644348719528870091760749269983154130274117580059936734061824476868326304618100865058486671547621248903978381903767793,323717222155306524097850703116367541207477152930389527615843846916358155482827383470704087176384579046000959784189662575845781665331914998,20048242619462265095868817140880214923175812755938715896,212686865177129277234371778177322166521,323717222157337536030831778116446860471780838660067947317675138812107742032796047962311080566089957019884649874197567137563000232223025403,4762839590477086539975267318148224249449775384607906386477823194851378650755352099552051793685860913759611108121751185841237108988,300276673296771962256464421051609743300034620405824883339656326725738549414434634950417379431121566512933269994608685991304241070173432065,20048215946388263435656073983938476744838397737595676934,4824311515603418567051399505022139733172372991545638225842896788279649039036704477005088139995534527041742592139028461520123177224,97837527029368408799940403532316999700097493781126166755631905402507597786176968452285616588515395238891922133320298377711028008286283051191355260408673425533199,70581019604872646355987730376976,177985057922659471158446615904480949684509418423686395790596557913389719427177698757985070290783741084832945259785544476885079423496853328463587813735,1457900028520967909262175485372355005508244318362230603570753022680803199706476301651515845463559617951387825713479720140882361576204482823404998707226993,29856974723799454256633254908504463,2651891483896260890432963492708334711056080573469358440791382839798024726972674915170585919115600452858916358282090013705429856760649480251880,39520683443714944244039182821117245606145518922379375330641816925771879856390858368093168211641840160150698366886248018090090519701998,21724339321180621899021641984157087238861987410490965488716731574483072170002468155025857848023719836806435297993928226897524938439728034717215222,6566530339164956117405396867503765642180367140647473225082295797038094846816979048204498552547302531446472932245418534351488078367331994270152085468518382509774130489855]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 90300337140504578387464404185693307299568762347532191630625783191501700488203004437626705424848145374959055291450985676434665550953481907834085742141517362209813122715174172926679339768078380892342179708056686566297337095285008607106442639126912316438459135004745032627739952372865151382952498305485589266311201354101606514261935083164657622903672663200339517936069067626490986062508759906111157120463851417834389071855577352867260395877517494901107670514080316735991354557498589139060683974535830466432665243099332572940000457657334979133580390183844255300615681509825698918620136277842793270809008242345436331945683571752655890925483764670545760525079687000222436095576941557398856303372767320796270320628981114441923817744771380216347500487911222797452836319895470216880100651663179031359929419939354011218516005565551625694761983295767681127407264004979348650845798621858174637876393257062375854307445376415071016567521327501201771194378098342043593100914190050736080377755664251430210036315221640695044920794394958983631500979048378092261755177353149186141474747663582741735983277176459185913812239980366774656694170628258746702188863591313645789881917392227822220108126990922495087598161320887176639355367599023009935909201878783070272574626906212110436581051122450145374683028164612038595621171816579725402541227886926104759524666457615880173857832890625629539878235347885704730540018776990616779748185209028485954822100318813390556542031341888039212541853456109690363501352043786343239244013916748858499809981256888980127733407923547636236167373447099885373709374225724447068929850622460933437411892922136813169390784027734754860688493708275493225891622821150382377676585705081904304982409579026346529712634745792226811389022379030889503461123221157974419334688975214204656923298730601481832036300798830946828194801843476269483004359540797370681317513338733218143406955282983181868928016896147464086798728520682634290425331752464820069113144855586141453874892874312487423985969031462568740722570764912669970847041444819996787973915250085109069600313567894151608265878956736882273057197184374461778877293627413368454952709593374670641287395621710538527641710061336211030594039905459817040516445719193303824574922248067820338623867231512040367908986407800950187632374461482643172520914738039675396360088535335683626974511176900281623115899724306303898247504907720202703068257383160512874344258214710146899106636677807392928900735161397997588195072412591862015560171157662269708265939178925719638884178450350230805990386070148386022491012256288536871848471947235120350652365225762416706092994865417901063831679389607487614469521745340507415284596289747448189651564479581089449049334899806340063643381872861771579644471821695577950928642458487835919446051276056849602371299625231876143951495758727062221822807409692422261376179261416108712312076610194150908781485185836833525803905812521281639947580963960985140648423436797599414375477393306912300356522102732622643987900)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [212686864880023667805880516603068525150,319628754331143074211932339129870581396902622132879026537893504601725290915074355105558532770937957787423980341884374942274188749985393271,323717222155305284537205292168008916692366150190667837121782678776787906469438367057494705174712490205294686882371419191652347807524825724,39516262470130039608969740460937242374593027480515662753882040042512324055597964394413896490214478089412515138816518093380206066772813,202063797620148746402053894692010582507469654076242,2967427747260402916223941404964564476472148,39516262470130190929913415797665051622781898325220642228863357271451789763375143258816237444788464477078865604162849745942249293851507,329669233399483757972621903179025918838,39516262470130039608969740460937242374626410435544973803649753531406239659690871820357960718639509790465350300527070098559273718098807,181450006979091444747634316875089816446,117296702050541110955075405294264974621119327873923,2651894391284441617430734425796892830604688131153899026392375426982966736462445325359545034794599012644640654422585984651507606153906364722062,2652188215838738116516238989946231905067413100483219060972070105215556828301763434055944131477088193247191888455349600356235349558363164879797,180784176036588915131298280519193996215,242262399290636569357085212952226367025073841729802357117274261169499322609520899258108812844410924404014689361106061327721775948122754288481529191141169254760777677935937142558346646236119,16257954406309025983210570371901684738496684143189405716796154718274509700829324380311713366882889459954256749050760822407424139364075388752498291948392904944179425273763737541720333441563430595583]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 23743019957281339375171722026725021665473619541727754773444517188789044593386782430949967713123588512084124484741608118401626458075638301464241722575175117516318567144884771790888345477997119096557410856559141985320878246401925997166123412376348767637703210115158611362201746877298573094404210106638482885355558408573556135708943807727263356873981398913537497034378850061197710058739582395211715829025765194451862259721724184478985879939371580600077904009867599773450704387118725140493142544998752163446640796310278258754110409785466905503987782992128414777939305205708067187246112434879429721613291393667207070270000879320526173271102541153543988183084927387771819639942368073471470153142905026854421008495769031932909117296806016554944968561044502265310389289437301156232907142423601072897273466587184906521564899217548749536266234362349693521898127593885056504238077300748778979796435609947191157746033472883225714982838159423993327344659799708435962510974468986605223479723798745047022313931455283689603953019081999080467679197377966718930765833567680606394596888184706736438108920955470903556100228613105855188344419342512509005705096512846260484357226447279372696941433154582684992267419606959393527911996923047232616865314447919709670097159653457336007099346258928561890344839467174301628542576375649503910011419206114135832670569800330846140196283529192929738032155348466437474394525415227319638895886743550811398970808296850238505364124103859895572040546185393370736109928558012760738211843402114244436317429716962403414828222437464556398439581912950410272654701467501540432109477746050518796732761800172391313035335950178166449447593694249544520780439810634778610511216837084754937888463202896953418965391638348105611231087172128767999499092778586196296525644360046536335194851251219764831668991221142847130197655050147277065430060658035470599484987171577626596791326836024730879415382060962412153629281520467972359308119041358668130667205495860468976125848488629246432778192551106124636823730261448646169101060159991013445831696000003944868489590152397563549963499258256760806682404519359329411158537966735759938525626120977831554378813729400301563477710529583811387242275134757750436770121005659439036999029315541002656167487735602202434394075605658646861563363468984979414534230331541783454643793055892125211605740424661649186544831684852133682426406051415192618750955988474049433257244792713633501474824002298784349876146347404063380874954229153141833979556022808006222850323381941593340832638931914342127999414885457024935372412288637280859948513239933549664379673987009842958751330217962459931963330487717109229934274608248129126280400966119801191887636780754603443992284777520726678649252490703309736655429697553159212206000651288358032397941369239865717083810393688885739407355348363811187051056899013)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [323717222155305862971272285549240606908110248613378498362344330607771277025384492627978430253191037745018253396218834979384550346432031809,4823762508560795850704314021110503219554812924685487168258689749733274246918998538140594822806293589282200058090249223545154546921,4595499056278104436561124893600967635807247578923016379919767552635927232330486248801971852424112770702638803762513576275638070507,4626639419799906677311952768016467381180444238323414775316609503434918665938255167369759040560296438625954282987376351615276657900,4716808941258283949382685739593265127478895674219330181228187851848241602488403900352534664976062026822644886221781101340480613613,323717222155305284476680113855997889532666081108160601391377136838386580200403774792853311749722598519613267795881274074969664438579342599,21724393284594901780866323356376637191433610963632656658003032419082751920277260131087074495122535477805049255492095296259262488549717998825483562,4823762508560795850704314021110503219554812924685487168258689749733272037207542194044930652199248425230517758466653012555445939542,6565765295510218608316899858760743352807096449298803880094430280195989456353611375107893798645719867550129699328785784341995588561528195041458422074104383008833575955804,323717222155305862971272285549240606902641854786745190626976886972116386910712218424268357431202877843703269525919622193150320884146351453,212686864563100137416446630164515630434,39516262470378117191263644789605329647434184406746575600302140968167026129626221580070962762923538313217200792247444727694000855821667,21238955100858185813172427980155454581642986167665354252203076043889302985204050403895919771825509175842962715053739747683697,39394265003588864980558138238951174095541954326447885166487510842590839771708177277716921690188895331157857267609752523133661716000114,4823762508560795850704314021112143924670113964872648262997017694750686299325603337791343665387156063722838139816152221723199122803,39516262470378107083416690518620473049308243607995475153149091327207991636046163179388040340737205725584351079223342559220165100285300,39394265003671527237397678144780198539348847616721838053098710669445453034130620907524442881852118938027736410916026474303310755114357,310488382512245526621306464119359862933394779757825962603555039696402818339070254551434340375624409718545912114721550552196092346824240503,21238955111941052258071986431777337125021445631440966683254323112434894456668402212257434826190263900299648568451264187313531,2651891483896270367909786326543024328093007435474584679356438324685098519361140757758817615134887682279631161273768120319540165581327644601728,36643776667020875414446503366165007657832878670426316782005423196995576378501624792600387341309090082041328838352730059624197816167809,323717222155305284476680113855997889532666081108160601391377123268669784954580226005719889370068134074823241663902389172800051192879230353,323718907942542242689524810844406367520101353895415005351485459435263278651642916858468623205600737179432090704538837413656906990992076275,21726717318708094390595966320560096263447930960986626877266625902899077659313803175176150335392487199088639021766752116705335039969783386063613439]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1431103055593767163173923807581910772390662731109103491502599249124905849245628470120865816953223620391417959084995710590900413140750263815434076939139735152254405033395531979529475776952984079149638663104272003099983422858797739897662093179392411703753411806403584064500281462271521791539023870258539461701816904667514395061094728280591117612175089429247482360698341842896616893348224685381336372557501446435966326602276980507102395861607845958114654606148811969291196979555648568958077368226899029057902337900312319965326166276877241803734929696462948124248239177682248839222474224429260343958328756968558255304631702413476100368030063440675391776630854757134131521345834741067201861502455879128550228939103286683116671891685991710007038833528842326721443588955624227941157275273986538847255128348196362984210744873048272673041962599907563566168607129261801637847832743374114524817577596926686267936910139262656787315628976731042326415249972529799803653870986027819053688855467079702122889169559460067100521970632755334085916411950357697562381896966476992042422342091415798949223289237502539183309610564850540453741982404261249428941524326526318980289911569668496433785976848391082965742550769266998663935753786625142841604396238152626571988322146551197849893546719918362826430561401558528283967480239101911608901604773791674542171430008364898128408302927649940137398807044040474152334663295228033365891082234011235942973820958059913869677331844570480907473017299696564260196066697516125215309466359704163699460469768426313725969194148240962181387457037380293142284290024618205069570751637396167970925957060419076937485327418391820965741380106135306320855271800229245354351127004274662511821706698156008031812645138231237030502174245142926618597495805080472232426481975868828375362345756076521897340265669293382680086457280252611064298447731963015443434054099985351741750005941618580057270215562727100812667335835088689248602912825305205319414869800428774959977049466734131692825832788301247153933502208016027279877289678953688131908873577607102080779617628336771155253147031601834770413355392817420250193938955932055056691392299738198218036974108921550973000012789969619543849913534265941169715255466959105841527418248273357837195364253099791106314358725025380379859600613888448880670844459015447080756316703799325925133769644749118665618048914585762844281710360608117995312695970002713202387888686640106793199039448370490094508257583996422000527135937544253701185550595533683036119438315668939536706837539346575173569641431537364823008106947266142898093880755036919731455579034192449727438823481554750633326367929964990300097764841882494236955390911501819618925806254339253920327171503355039703814305826601861661351354421465386145199159923835384096472842084671189628495815111743966878768117066535459387562899618771578922312277402087345331412342339262582949454146666071362213793316677679396766077530276632)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2592645886335227760397024899921316160653244962886766277424199810350685691971690213033225980944441522434071329638910635743]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 224 s15 11776 (Replay.Compact.unpack 224 11776 1225218271959117519921952947737301670750106634666183560329390567471369031710516117730891542761179895180162622851156834115707394762983238581131429622001683812367413767364656653878241767864406821013048682800744729447053841563514404054620019797349267919133875814172578417863577395262332575459386823014993141057582346214259451964768098839173030474224322306923568516233886635690534398868438245561653253242649176552401383432173424851886659071948670483419063019403521825746834611531242756247136292658235185085094510569101040574164869232030174627343885479365293315869459779198531357488372675978367403448543732339173920771261544799851628675144846239548046398222256050447549120735957317902484293340376918284085720369579270864313319512665349728829369625006370329824769113826161952815715351645682071962460059841409362808249351938436220700626770288262601535340611016964476413717278790279862165248282413326478738973418472860749990909613472922803545495699429897298716771416752712745754132245504755982168075231236220086227211072838861409442396051662715252786177270558129126653622145912680614824360782311041838128553168623206208354519533399626479048578929905442416450553227028895556711638864622762322972700770493009523647755184)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202709112923480542759964441372949764274933368498040583728602483529892233832 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11999
  rw [show get s16 11999 = 235202709112923480542759964441372949764274933368498040583728602483529892233832 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202709112923480542759964441372949764274933368498040583728602483529892233832)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b24 : f 24 = false)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b53 : f 53 = false)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b117 : f 117 = false)
    (b125 : f 125 = true)
    (b128 : f 128 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202709112923480542759964441372949764274933368498040583728602483529892233832 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202709112923480542759964441372949764274933368498040583728602483529892233832 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=48 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=106 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=234 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b24,b26,b28,b29,b32,b49,b51,b53,b61,b64,b65,b76,b77,b86,b90,b102,b112,b113,b117,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
    exact eq.mpr (j9.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b28 : plus l z d 28 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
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
    exact eq.mpr (j11.mpr trivial)
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b24 b26 b28 b29 b32 b49 b51 b53 b61 b64 b65 b76 b77 b86 b90 b102 b112 b113 b117 b125 b128
