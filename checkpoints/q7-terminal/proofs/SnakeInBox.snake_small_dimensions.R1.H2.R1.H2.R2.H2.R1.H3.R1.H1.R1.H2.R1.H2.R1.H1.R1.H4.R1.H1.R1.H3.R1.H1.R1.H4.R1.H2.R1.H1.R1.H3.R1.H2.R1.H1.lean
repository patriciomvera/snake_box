import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588025)) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4489617)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 4506053) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (leaf 118209782161559) (.fork (leaf 55597677) (leaf 42548682827))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587997) (leaf 1129071441495734758279360872520)) (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 140200551768223)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 72018749857795))) (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 121510599237829))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 4292977)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 141304358904001) (leaf 59930162339885))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))))) :=
  ⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309))) (.fork (leaf 43219853397) (.fork (leaf 138005018599635) (leaf 38118957065))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473219) (leaf 120409073868827)) (.fork (leaf 56728311) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555))) (.fork (leaf 124807926014083) (.fork (leaf 130307766132963) (leaf 85222285795459))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (leaf 601)) (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 67627146567755)))) (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 4571533))) (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89618989211651) (.fork (leaf 4506029) (leaf 455724622579))) (.fork (leaf 42817151055) (.fork (leaf 123710025097375) (leaf 53598585)))) (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (leaf 67626072629275) (.fork (leaf 107213323526147) (leaf 4243787))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102815008776219) (leaf 141304358510783)) (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 4260137)))) (.fork (.fork (leaf 58384681) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (leaf 42145980485) (.fork (leaf 435992208065) (leaf 122606218076303))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 19 true (by decide)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (leaf 141304224686273)) (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899)))) (.fork (.fork (leaf 54352341) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (leaf 476933612333) (.fork (leaf 15976165094388424707) (leaf 106115288719541))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 123708011454609)))) (.fork (.fork (leaf 4571523) (.fork (leaf 4538779) (leaf 1109271653573455062324326170688))) (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083)))) (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (leaf 138003407790235) (.fork (leaf 44964896879) (leaf 4587973))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55614063) (leaf 31339772813353)) (.fork (leaf 53565813) (.fork (leaf 88521357598865) (leaf 57465681)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 123709622493337))) (.fork (leaf 107211712913411) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) :=
  ⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 123709085573265) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 4243837) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454))) (.fork (leaf 453979579121) (.fork (leaf 53205321) (leaf 851768033450251791294590943256))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),(monoC true 11 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 15 31 5 (by decide +kernel)),⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224751841) (leaf 4473321)) (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 58203051)))) (.fork (.fork (leaf 457201197817) (.fork (leaf 4522423) (leaf 136905641205941))) (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 4530727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 4522451) (.fork (leaf 70926889607261) (leaf 50601672770))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134706081079523) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 57105189)))) (.fork (.fork (leaf 131403384741935) (.fork (leaf 141304358969569) (leaf 68727060930605))) (.fork (leaf 15940171481205268579) (.fork (leaf 1208302022488926717672722595944) (leaf 56187573))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443643552467) (leaf 124805644050563)) (.fork (leaf 58022805) (.fork (leaf 53823291506) (leaf 641)))) (.fork (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))) (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 120406926319643))))) :=
  ⟨⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464449839883) (leaf 129207986053219)) (.fork (leaf 137997098901619) (.fork (leaf 70927023825015) (leaf 52212482138)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 95117218521101) (leaf 631))) (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407711) (leaf 4506031)) (.fork (leaf 4227417) (.fork (leaf 141303956250817) (leaf 123709622509721)))) (.fork (.fork (leaf 128107132035209) (.fork (leaf 16516663028424859803) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 4473335))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58399683) (leaf 85214097530891)) (.fork (leaf 119307280507029) (.fork (leaf 458543538941) (leaf 136901614297269)))) (.fork (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 101716972740661))) (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))))) :=
  ⟨⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 4 (by decide)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 57729259741193))) (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))))) :=
  ⟨⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4432411)) (.fork (leaf 4506055) (.fork (leaf 16079778123998781467) (leaf 136905372803273)))) (.fork (.fork (leaf 458812007165) (.fork (leaf 665) (leaf 141302345244833))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 18 37 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 437603017411))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 56531679) (.fork (leaf 4424161) (leaf 54532587))))) :=
  ⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858284177) (leaf 72019286728707)) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 55401045) (.fork (leaf 615) (leaf 822053845287203943693542785036))) (.fork (leaf 141304358772929) (.fork (leaf 68726792233005) (leaf 16516627844052246619))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183)))) (.fork (.fork (leaf 4407759) (.fork (leaf 58186665) (leaf 54494462076))) (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 17 35 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078370853) (leaf 138005018599603)) (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749)))) (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))) (.fork (leaf 132507192058031) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114909770817677) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (leaf 98416693764227) (.fork (leaf 55253571) (leaf 52822711))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),⟨(monoC true 14 6 (by decide)),(incC true 1 2 1 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 105015105675311) (.fork (leaf 16408510665058967587) (leaf 56171187)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 4440573))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 140202833862815) (.fork (leaf 4530727) (leaf 106114751766673)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289))) (.fork (leaf 16480616639220310139) (.fork (leaf 4440557) (leaf 120407194820635))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4588001) (.fork (leaf 114908697059469) (leaf 4276521)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 454248047345))) (.fork (leaf 629) (.fork (leaf 67627683438675) (leaf 122608365592731))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (leaf 140204578889919) (.fork (leaf 15971660945005240323) (leaf 136905372803301))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456953) (leaf 58384743)) (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 4555235)))) (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 911196409186092209084383756336))) (.fork (leaf 96218475782191) (.fork (leaf 56138415) (leaf 136901614280857))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 671) (leaf 4505997)) (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (leaf 5218380) (.fork (leaf 123710025162911) (leaf 53582199))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 87421577486363) (leaf 125909315919971))) (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 4301323))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407803) (leaf 4268551)) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 122606218076311) (leaf 57269049))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 4506089))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56351433) (leaf 106115691372703)) (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 476799378221)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 85221614641283) (.fork (leaf 136905641074869) (leaf 123705863905425))))) :=
  ⟨⟨⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (.fork (leaf 4538755) (leaf 4489627)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 130307497681093) (leaf 117110136316053))) (.fork (leaf 452771472107) (.fork (leaf 467805692693) (leaf 141304358969537)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 96217938927759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 7 (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 40133315338245))) (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 137997098901611)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 70927023825007) (leaf 42414448713))) (.fork (leaf 4522461) (.fork (leaf 53401953) (leaf 4243789))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)) (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (leaf 54483429) (.fork (leaf 4522487) (leaf 478410187567))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 136904835899593))) (.fork (leaf 55990941) (.fork (leaf 442032743119) (leaf 4440565)))) (.fork (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (leaf 4456897) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 7 (by decide)),⟨(incC true 7 14 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104127590573) (leaf 4456929)) (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 51272843340) (.fork (leaf 4440549) (leaf 55417431))) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 53188935) (leaf 822053845287203942044074016780))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 141304224751857) (.fork (leaf 120406925860891) (leaf 119311039013061)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190)))) (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 99513654517813))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4505987) (leaf 4407707)) (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))) (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 54155709) (.fork (leaf 4571565) (leaf 4465183)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (leaf 42951385169) (.fork (leaf 4555249) (leaf 123708011454623))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132504104607917) (leaf 123709622395033)) (.fork (leaf 4407683) (.fork (leaf 16476112489837125755) (leaf 102814740275227)))) (.fork (.fork (leaf 56695539) (.fork (leaf 54712833) (leaf 137997233135739))) (.fork (leaf 95118829920301) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 6 (by decide)),⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (.fork (leaf 53385567) (leaf 1025081454921766890906921844766)))) (.fork (.fork (leaf 141303956250849) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (leaf 140200686117023) (.fork (leaf 1188499817268455151218130681952) (leaf 478275953455))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7147429601283) (leaf 140204578824415)) (.fork (leaf 85214097530899) (.fork (leaf 55974555) (leaf 101717107974297)))) (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (leaf 70926084202577) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 7 14 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 40266702889))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))) (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))) (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨(monoC true 19 6 (by decide)),⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5218508) (leaf 140202833862863)) (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827))) (.fork (leaf 127008827564131) (.fork (leaf 46574649350) (leaf 4538849))))) :=
  ⟨⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440571) (leaf 454113813233)) (.fork (leaf 42334217674757) (.fork (leaf 1178586625400023222798062420060) (leaf 67627817787491)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 461630923525) (leaf 58219437))) (.fork (leaf 140204578889967) (.fork (leaf 457335431929) (leaf 4571575))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 123708011454617)))) (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4522395))) (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (leaf 138005018534011) (.fork (leaf 125908377215173) (leaf 4440501)))) (.fork (.fork (leaf 4260209) (.fork (leaf 141304358904033) (leaf 1010224360840251973481320742936))) (.fork (leaf 106115557138605) (.fork (leaf 46173003905) (leaf 443777786579))))) :=
  ⟨⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 643) (.fork (leaf 53762445) (leaf 138005287166179)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 4506057))) (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 4571567))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (leaf 123709085573321) (.fork (leaf 7129) (leaf 135804116066455))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel)),⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (leaf 980510172086854270676569718796) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4456849))) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588025)) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4489617)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (leaf 16084282273381965851) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 4506053) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (leaf 118209782161559) (.fork (leaf 55597677) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1129071441495734758279360872520)) (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 140200551768223)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 72018749857795))) (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 121510599237829))))) (.fork (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 4292977)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 141304358904001) (leaf 59930162339885))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309))) (.fork (leaf 43219853397) (.fork (leaf 138005018599635) (leaf 38118957065))))) (.fork (.fork (.fork (leaf 4473219) (leaf 120409073868827)) (.fork (leaf 56728311) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555))) (.fork (leaf 124807926014083) (.fork (leaf 130307766132963) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 601)) (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 67627146567755)))) (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 4571533))) (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 89618989211651) (.fork (leaf 4506029) (leaf 455724622579))) (.fork (leaf 42817151055) (.fork (leaf 123710025097375) (leaf 53598585)))) (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (leaf 67626072629275) (.fork (leaf 107213323526147) (leaf 4243787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102815008776219) (leaf 141304358510783)) (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 4260137)))) (.fork (.fork (leaf 58384681) (.fork (leaf 51809779796) (leaf 55450203))) (.fork (leaf 42145980485) (.fork (leaf 435992208065) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 57285435) (leaf 141304224686273)) (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899)))) (.fork (.fork (leaf 54352341) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (leaf 476933612333) (.fork (leaf 15976165094388424707) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 123708011454609)))) (.fork (.fork (leaf 4571523) (.fork (leaf 4538779) (leaf 1109271653573455062324326170688))) (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083)))) (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (leaf 138003407790235) (.fork (leaf 44964896879) (leaf 4587973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55614063) (leaf 31339772813353)) (.fork (leaf 53565813) (.fork (leaf 88521357598865) (leaf 57465681)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 123709622493337))) (.fork (leaf 107211712913411) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) (.fork (.fork (.fork (leaf 56548065) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 123709085573265) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 4243837) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454))) (.fork (leaf 453979579121) (.fork (leaf 53205321) (leaf 851768033450251791294590943256)))))) (.fork (.fork (.fork (.fork (leaf 141304224751841) (leaf 4473321)) (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 58203051)))) (.fork (.fork (leaf 457201197817) (.fork (leaf 4522423) (leaf 136905641205941))) (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 4530727))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 4522451) (.fork (leaf 70926889607261) (leaf 50601672770))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 57105189)))) (.fork (.fork (leaf 131403384741935) (.fork (leaf 141304358969569) (leaf 68727060930605))) (.fork (leaf 15940171481205268579) (.fork (leaf 1208302022488926717672722595944) (leaf 56187573))))) (.fork (.fork (.fork (leaf 443643552467) (leaf 124805644050563)) (.fork (leaf 58022805) (.fork (leaf 53823291506) (leaf 641)))) (.fork (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))) (.fork (leaf 136904298930329) (.fork (leaf 4432411) (leaf 120406926319643)))))) (.fork (.fork (.fork (.fork (leaf 464449839883) (leaf 129207986053219)) (.fork (leaf 137997098901619) (.fork (leaf 70927023825015) (leaf 52212482138)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 95117218521101) (leaf 631))) (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4506031)) (.fork (leaf 4227417) (.fork (leaf 141303956250817) (leaf 123709622509721)))) (.fork (.fork (leaf 128107132035209) (.fork (leaf 16516663028424859803) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 4473335))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 85214097530891)) (.fork (leaf 119307280507029) (.fork (leaf 458543538941) (leaf 136901614297269)))) (.fork (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 101716972740661))) (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 133605897822307))))) (.fork (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 57729259741193))) (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 4432411)) (.fork (leaf 4506055) (.fork (leaf 16079778123998781467) (leaf 136905372803273)))) (.fork (.fork (leaf 458812007165) (.fork (leaf 665) (leaf 141302345244833))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708))))) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 437603017411))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 56531679) (.fork (leaf 4424161) (leaf 54532587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 72019286728707)) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 55401045) (.fork (leaf 615) (leaf 822053845287203943693542785036))) (.fork (leaf 141304358772929) (.fork (leaf 68726792233005) (leaf 16516627844052246619))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183)))) (.fork (.fork (leaf 4407759) (.fork (leaf 58186665) (leaf 54494462076))) (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 53778831)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 138005018599603)) (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749)))) (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))) (.fork (leaf 132507192058031) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))))) (.fork (.fork (.fork (leaf 114909770817677) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (leaf 98416693764227) (.fork (leaf 55253571) (leaf 52822711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 105015105675311) (.fork (leaf 16408510665058967587) (leaf 56171187)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 4440573))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 140202833862815) (.fork (leaf 4530727) (leaf 106114751766673)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289))) (.fork (leaf 16480616639220310139) (.fork (leaf 4440557) (leaf 120407194820635)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4588001) (.fork (leaf 114908697059469) (leaf 4276521)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 454248047345))) (.fork (leaf 629) (.fork (leaf 67627683438675) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (leaf 140204578889919) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))))) (.fork (.fork (.fork (leaf 4456953) (leaf 58384743)) (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 4555235)))) (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 911196409186092209084383756336))) (.fork (leaf 96218475782191) (.fork (leaf 56138415) (leaf 136901614280857)))))) (.fork (.fork (.fork (.fork (leaf 671) (leaf 4505997)) (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (leaf 5218380) (.fork (leaf 123710025162911) (leaf 53582199))))) (.fork (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 87421577486363) (leaf 125909315919971))) (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4268551)) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 122606218076311) (leaf 57269049))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 4506089))))) (.fork (.fork (.fork (leaf 56351433) (leaf 106115691372703)) (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 476799378221)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 85221614641283) (.fork (leaf 136905641074869) (leaf 123705863905425)))))) (.fork (.fork (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (.fork (leaf 4538755) (leaf 4489627)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 130307497681093) (leaf 117110136316053))) (.fork (leaf 452771472107) (.fork (leaf 467805692693) (leaf 141304358969537)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 96217938927759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 40133315338245))) (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))))) (.fork (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 137997098901611)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 70927023825007) (leaf 42414448713))) (.fork (leaf 4522461) (.fork (leaf 53401953) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)) (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (leaf 54483429) (.fork (leaf 4522487) (leaf 478410187567))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 136904835899593))) (.fork (leaf 55990941) (.fork (leaf 442032743119) (leaf 4440565)))) (.fork (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (leaf 4456897) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 4456929)) (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 51272843340) (.fork (leaf 4440549) (leaf 55417431))) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 53188935) (leaf 822053845287203942044074016780)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 57252663)) (.fork (leaf 141304224751857) (.fork (leaf 120406925860891) (leaf 119311039013061)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190)))) (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 51132995575837) (leaf 99513654517813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4407707)) (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339)))) (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))) (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 54155709) (.fork (leaf 4571565) (leaf 4465183)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (leaf 42951385169) (.fork (leaf 4555249) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 123709622395033)) (.fork (leaf 4407683) (.fork (leaf 16476112489837125755) (leaf 102814740275227)))) (.fork (.fork (leaf 56695539) (.fork (leaf 54712833) (leaf 137997233135739))) (.fork (leaf 95118829920301) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (.fork (leaf 53385567) (leaf 1025081454921766890906921844766)))) (.fork (.fork (leaf 141303956250849) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (leaf 140200686117023) (.fork (leaf 1188499817268455151218130681952) (leaf 478275953455))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 140204578824415)) (.fork (leaf 85214097530899) (.fork (leaf 55974555) (leaf 101717107974297)))) (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (leaf 70926084202577) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264)))))) (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 40266702889))))) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))) (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436))) (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5218508) (leaf 140202833862863)) (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827))) (.fork (leaf 127008827564131) (.fork (leaf 46574649350) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4440571) (leaf 454113813233)) (.fork (leaf 42334217674757) (.fork (leaf 1178586625400023222798062420060) (leaf 67627817787491)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 461630923525) (leaf 58219437))) (.fork (leaf 140204578889967) (.fork (leaf 457335431929) (leaf 4571575)))))) (.fork (.fork (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 123708011454617)))) (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4522395))) (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507))))) (.fork (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (leaf 138005018534011) (.fork (leaf 125908377215173) (leaf 4440501)))) (.fork (.fork (leaf 4260209) (.fork (leaf 141304358904033) (leaf 1010224360840251973481320742936))) (.fork (leaf 106115557138605) (.fork (leaf 46173003905) (leaf 443777786579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 643) (.fork (leaf 53762445) (leaf 138005287166179)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4465183) (leaf 4506057))) (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 4571567)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (leaf 123709085573321) (.fork (leaf 7129) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (leaf 980510172086854270676569718796) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4456849))) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,8151543455005983469011308597,293691324573025657984432313730917140805674176589,64095750325580225478420028559446,3961659608259595000986059673688,64313627772494452406802274422873,127596536630518583394,116292382422731106390115,8451416384296620163979120742,8448998237509485726276882537,8451416384296690532723298411,559878120757257931113495510918467723,293691575020847711795141422774628210587077808273,147384471708,122368679916897112228,8151540208379026496130224293,3822993396831870252159535780006,4476666848432160529054060122280,4476666847251496850742610890921,4476647504438383016675815592106,36775956651,38923702444,43219194029,45366939822,49125494959,52884050096,53420986545,53957922994,55568732340,56105668789,56642605238,57179541687,58253414584,59327287481,62548906170,64159715515,64696651964,66307461309,68992143550,170744811711,65205646986681122304280148152512,1901354979522,1907260625091,127989809984170758341,15624128417435856,15575371702440145,1038482444534174224814292,8451416384314775299976958192,303476245283290184458277109,64095780548725715844149396214006,1761687081217,534384122154074030099481116688617733,120540664071,150605435144,148996395273,133428187405,149531693327,64095819234351943512282986811664,54766539026,297762730938119461884599637816354279700,129132171542,35846829956313368569079710816250381755060504,1200341533860421441271563722594016331220651531157606687,121467608145554379045,117432083801528930610,121503834853592469812,1344012992422486294958008871585589908982561201649193280,252573684006177816238196290913606439233,2463393257442783282781575497708329298726479858864465,8153984033592630577723019604,4482700129461215894136961126892461298006,106551312390378294972759,148461097304,146850484569,1840079802714,959924146214113622600290652,3644632100508856551023087980899,328339924373105307060460657119346495844,15324652449206632,1797660381547,1803565961580,15320253865824621,1031704150026294503215476,1798198038905,150605697407,148997968256,126769088193474859394,567164715057864448183450861143331205,1846523040134,1852427899272,121503641340619854217,1834710438282,15223485031092630,14682447462109593,337644682622688423273093138116352283034,121467801659600867739,15474204284391836,15421421283807645,148459786659,123125328636371276196,15131114779873701,69235813989854400959545846600103,119089606531404501416,126764729727234609577,38682501290526603175637321275183071092642223,4721985020816235739213540194724495856051,32129357318943664109058115315831220,3268289863133344097525284802997,70581075010332554258768285503929,1051739546661867618931133,567179788214572678761046820105851333,147386044870,4615343940339763719919879950791,15025548778312140,15175076990783949,8536047980341835442569941466,129132630492,2462637529789495477024555135287505791051765194527211,69927305056287634861903425376749,14928779943711214,122296565148254540271,127161046494980149745,1051739115552189626388978,8398524109233535368553402867,8345329897430965788102201844,126372767029025149429,8371927150906203168004215286,299636857867261450988403533979826810978643841527,300618112434068281346692767239798214518072513016,27585295333006009325259093646643705,4721979650988901064767767952594752573951]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 48036421159090857185022835491798037607696954961556927911122255602449495402264653593789046202673711186211466631998984721474662133111709037924102214582648320907399461613761388239342948862859667379526452031445950947508252828835954118132215319792642800435488738086567718191801658559598558816068186423383400873545535532559364830397851629337956660129101196953592562366181217046860257594198184210907512595046001845866267493863680282507624422324575374701477521043385517427439451801900896651387705801090477177430238422080667084881191443650988850961947426982771111880244284979534086236923084395398024014525555630163608478197923614383683133545555436696091268390553049595527352835776156717028012270549412558413611956661945406479154398610606608058058484956739013529764279536252315161874128118467613970511421403309946898478028259409027208667793134312535312971056930430406232248403330622821695179236918316159676745583537389356819124096618001128312513442967132414176404346027832388688561216919374562277340946677984004923642729919494630290091630803331516568051141680887333377429680376692845263997420420671059924707462468223618732373081929496034144494694783228306196373060605442871817560757905202649232661953043837391481698892168895893122013933117144464156701916657813920393344919380545190451665734493764762338540870648927031701386583309772092768726435625716494392235986861487233367831389483381441418121625448257977900159519559644675854591117654086966487017073618134577701621263984427115034107555221358627178908971951305654448813623457770879241634416227427457111015332848970054647397414869476196746635632067173559221477136017220840157410118373115215823630440303715605587250296218726101532552973324864218265565393948684166677088916534819599058192334084226793227197441881055383112604520228629660575918643356623666827468400579046348530146677848471482331617226665359029570031377279860566390000461898500498097582210982705527801844339845177757960713153886705696221261528677504638733784333489074709634548708434428552984842554645021326952556750302913198331852482081514413103775203399095597150120287608149242170497239747972850555434106681239067109448781363230916448885129538152355326472789333384003559853831137126438882784859254971487832335895195027980551948501557753909516542323609649198513861888439680311863063050218430252837446735795504132220167851794758368767194061474992862830224711889407089491821334287888763946884276209578793458339364544613948600270093959718059941024667303705218599344575212061783609404876951967223856796012874735805668849469636834755546008771936120967891953979046668319013452243482714254812331844505300851815560477288134827182091104228225145390486684208383304110478145445762579971440025962426917235713977802031013638745016537342097894858847278501455505484129664421607750256511320580016177035551875505205674098824647443689311570073718915525506319613521045242849186131403263921194198034407559529253237750102970936738824982481336740658079310199848155984154330078412684616095682131592753779528180326683202261779390961136425765115853678162476792933624632711885641999024671733017761804856991826031977975536315730687429655422928078396710317996907327940913571490386785860117344215975808447806583474711216066287957141028544417848007709508405938753825093557355743085446630022147451011252951008910103655243556597614060246415407307294666112589073346086798776285660032733250993389610)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [128386126751916298774,8451413137669663191098036761,38944454999495923014058473184825885,1041729071504341245628960,121503834854666342946,126764681347112178211,123918058929422537253,4971874301383395579727426818598,124314230557874655783,8451413137669733559842214440,121936281575574475305,150607008298,3367337155829698736964179202603,1870148244030,15122317612913215,70581075010332608579074835452485,15623750214062664,271179793743935201531046476141237637712,14981562944295506,35536663516926800410117125085893203,69235813991036703948119510979160,4736615763168766612058005986942802563675,120540926557,4391827956366854029754321844797257650783,133427139168,135576195683,69235815202176403069772645077605,147387617908,297765327136073585753056527721607205495,2439313500914829728055489241521398810153601,297767761025218769955777777254577214086,15623756119839367,121900248380509000328,4446932103659464068746516370058,334986226591506927531424716490396045965,46710264462,148457951887,1822360900262,1038482426519775446143657,297762730957926503398663511738679300778,1798197318315,122296560900822831788,1845984662240,1038482372476579113145057,1845986104035,1857798705903,1039013189845046065785837452251644537628355616054796265958775292041331426994489633781837828862,140938351359,117432079554097222400,271180036934751020713509114522490376962,244597423456874819511891398246761239299,1031694024579704590013190,133425566471,91502350277369949736028599483954498310119291525400208321976783790510869,2463394331079943277381742969529662889707948526899990,36843219267795362675362925625846765180785445,244597423595527730689330853911855600422,294727840996220448749187999027135463502643303209,8451637450077511537241461549,14836409692427054,294727710327791551108818029091286209703650104116,64551381168808963453445864526649,6384875891074978738000994507297775034817111630342965444481919513210881411486535,2463369707855853634443538035989833382056729543545672,20317595177274825520098083668578875383694102652409451343,128386078372599272275,20317595177631637443274573638843446876056476436505138011,67037232481264139153659410846581,66819355034349912225277164983158,2479444441692540809693071748245313149370074449154937,2487482700697860775743192014825252705978182078141306,2495520959703180741793312281405192262586289707127675,2519635736719140639943673081145010932410612594086782,2463370778291623163913448829704310469178081830605697,15276268031677314,300614889265531668149952998727319478768526005133,8318655609919902329097786262,8292059241888380487254250391,8265462873856858645410714520,8238866505825336803567178649,14735224557114268,14227716433974173,4575714142308998702820921643934,147385455519,559878120757249813249022404493906855,20317618562014646660897754868065341828947164715521512374,4338039321449963725856814863287,4337971620718603565688125330360,274454940333379726998606783,421294367103650763676086441013646765377083013492206781189237248968,148459983817,123918058931033347019,4912455596463784758257938600908,297767842154853557047076794422966358990,303467979844908465599124435,69235813991036703948121926898644,8451637449356935600889205717,38682441475266792854423040459743572257477590,36347989608005851935649620457165783,297762730898501753850008625132058186712,3644650234838908657026756776921,2069083619378608670623304015164262036444122,36997363477330665144080504037938139,24015403004543931401038843736167388,297767842154864438117323086832750040029,297767842154857184562459473043582358494,38620193939783666787487944146785248,3961659608259324778411347678177,4516285764802221305012859180002,321692972949234104031969997296585806819,3644650234838908665829292250084,3644650234838872628229737812965,332327446071478709594743429250420478950,237950228842168451241629766703257949159,4516285765982939033117445460968,4516285765982939033117443494889,4516266421989107470946063881194,4516285765982939033116906623979,4516285765982812925730270483436,4635142516864261006841076126701,3406956073380423191234962265070,4833208089955706870690890388463,4833217762395335503453114078192,327010534009101211001715308070612407281,3961620920271913868842934473714,3961659608259595000986596545523,4575714140242945341170752361460,4912455596463820795857493038069,4912455596463820787054957564918,4912455596463820795857494086647,4912455596463820795851050587128,3367337155829644687171580990457,146526066145070976717710275041220724235848904053754,200237143608161020100471015685572772423209382810619,1762224018428,1810011362301,1810548298750,1834173502463]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4669002692376830004430797427910728963008165314182844078333177209170520439627402499167998266720541270203853991705884721287398256237126497341893718150321435130837824171667961859752763274022963278607802556008523790623524990558242298437453243830407657958227367108048409542328503537719184438401562297402202721246051062966404522886881195279744638912155353494891595881351831605016271156426508713405410142525984878300645419400122798016718413566432797940624593489893796733839056964773720417625139722481176658142164639813229040800570661760466607586052440342423330390076633049042958663949491095180535341332080662337573855291586815795468661740200201368325116933543836576467025531524477755459117941962127301892065433099181144753157322274724438180045627383171361744421515580426730162755905334301191588384730429309616366891678049851283037047004954709718762409397741030835185907643014959733362264153911010070932683847066188943174209580898666283712573508483631133934425640539135700450265192691754633210331143952283855122004968735300645106178566361144590426548522365405934993017205151287811695012226616949075343035264009833853906507394263621413922711596718732842915656339972862375007003920436267777130566732350920022507369787791943089089367899316293805225952391183659541582235611066790525960892599631396986830649234480299415373802173196557248126600957040912569381388119337223290112834982852841265386114869739030365680542162502059081323551599262914361283293224959569353724402778057194579689863083204097883670282811297819865030649115338103031192389907223505637403975612914497431916925779553021905549135203626216534361081275809962040718038746698619191828676721152827363508079404492844787138675055031316198218631923610526562233123680677308460854283331265424246502269761009364817135210519982148588755127914736838060543508444188507574002623275490799302997728411120448346619554085021042069006777232623892092746891055326858913737246924828410376938288068584698973631076487317336987796510397540280076371712187169359157558862073435872759245650737783078657965138632234867900305781263662024685943287035936027149572521040124614352742487769319599171083581108795319612764468160473092734056616510030139622331203754524039652748619335209482812904424122722092237046459794797801772819729728132015457321343276693391525171952647804226429528864370484460027481753391936891154294045115207584668277934873714625728129634132496468243024414998841955927338115824100096533437338279397112338658170575965183839072473744993099040701920617692271639137045678070837388698787749757207552468419218427500809600592557973776410424815141912626822138156894231681940967457937171961227052953179708459089658083972672949475082498284751732807589319255140097465874616138141811925830269097952463169927962193391690630651769296449747274850255756665551002831989129957792079307729977570626530082920593391796868451731238328295514774030705304930706618404130065327810229907433672030525089001065549224711289393626829669202106526166771142892205926739266959560412287623031033931210218839550401701080748317619416900570359419315209525436651223848923161814762331600385577466875780534122209034153998704323676171913993899228186409281426228055941674780951186792092855551917316823242498840103741765135028531433393648201753885254362328884907203797445714587229906836940101968729618824111265206771476969098943891504520035265117888933048441090383513526088416004248365758834169816304923177306457620247293815720446144367359681026764168278852782489223562024)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1881960846336,1894310384641,5486784809631421341623958737922,44785719597174923942692205560665091,44461201043516497215909049540088836,44947978874004137306083783570953221,44786076203709068153779755927016454,4736722380576216223084564762222084166663,146312958984,5397653126802873961831221793802,44217812128272677170821682524656652,44218069622222537542325996582736910,44218168734806821381909232891008016,7883151592712914041070687254,139865723927,139865789464,139866051609,2836760639152245844196677129530331121488923,42269789607494636109080268566762525,43893293574614250444038526504080416,43893333193531506056603218662593570,150606418981,150606681126,5556109451831402637018309694504,45516064608692549449367529447625772,147387094061,147387552814,5437267208060006130627993769008,148458935345,148459656242,148459721779,148460835892,148461032501,5476881289317138299424765744183,44867027501375695995801217406473273,44867086978116139380684467528078395,148998231100,45029346254945352744076045538366526,45029465118952888198867122942448704,4482841781572202090898263411151802995777,125539552712201344067,126332283006326477892,69235813992955435547764557419591,123125328637445149773,11245419126557700415155832441857831637219196677773053573502836249681,127989809983096886354,8615846824533484254498002003,119053577582696928342,123125280256248845400,1363491687994654563506839062950099291920629539451988656502445147,36843219267795729181776880734129774940722271,36843219267795768795858137866298572786439267,554523564621892117937061686239761511,554523564621893003380777224298435689,124710789224084608108,125539504332078912622,4586521565243464228630873813984763253873,125539552713275217011,4601143073207005451210001295472451392630,4586521565253371375722615702271308928121,127125013299914675326,127989761602974454911,121467801658526995585,119053577583770801283,119089610778836276357,120710959421247788166,35977481770104450542845645762856848493483143,7991968198422224904444122249,4453598765664926688139461968050586981515,165313915777686106574238527095725477236198036266282272265357,298786750894781312776087301023970678516867601553,2967424424514961720574726897470906058249364,3010980567480841843898038847222172389315735,4476666850645769824497083454617,4476666850645913948481252332699,4476665639506340921022762554525,372865004977403111787967038859983099040,367548092994263448296351810618861720739,38620203875944978200125131056845991,40080557174451331428278888808518824,297767842154864438560189090580207244457,297767842154864438117377160818630595754,297767842154864438560189097180766672043,26773998937976510772478590708946092,36835133924361464179372770690438318,40729594281769365617581106337092784,40729594281769217737377141439009969,297767761342142300788023589052633584818,3049100169323353699370675084865398802060468,2967429742643968674291387691840130201851063,2967429742644047912125308513112351477241018,2967432401262328468139465179081774431311037,29856826167367814509814035403674815,51427535046832368612803519966610141151365862663715139806041280,2447661063330048512720323292452462393123468067574982,4331965722258202627208587964369940354257,69909253375505328485190044751061,8533844406189608695457748183,37212347222892514637212996701470864545584345,1051738321682768973370593,8478009210553279853588747494,567164715056655078543100153860986089,64551342483182735785312273929450,4601143073207005451210001302069521159403,4601143073197098295116248308012542858476,8615847119681389467405227247,68344497162750221343874805241074,20712691683681288678605502661463685650860123756666393847,36711272118320581805234073710489597460452604,118693197253530555645,1051739150345117590459647,8534839054684247048303482115,11317822934017877740000926671408590366481162901375874621549341414660,68297809619693227273477345739917149872511682560794400573723918,70580908382810644895949970019601,1390408047244810152659487151191967752863607793109952377965876504,559878120758468183801602772959040798,11419337388782862133433679385254827665741583648,359576782283967649014792691971842217250,298786750894781799593531869921193022049281185059,559878120776602071095822210579633444,2439314167962716772951626198374783740024101,8425041082045989695397926182,44217574414771062262949809348252968,8424816769656296485252338985,8478009210553350222332925228,2528404746543126057452895190141308630528548189345069,771894371747635569340088828707467813796455296419388605271695101884847199536,4601143073197098299838614790882188072242,529029348126754341461529853155185971,4333299087964585534618404165182371763509,1041729107541934894617913,1048517509358860717888826,69909257002875335211928843457852,294817087559744044178730406011473576973830296908,576495772315336434556851234006439245,8507248038050211569595913552,8507248038050141200851735890,1051739150345126180394324,52814989878483836185801756122929566613480960766560275300179606117955877568874911075,567244099596145945448374876422083942,124710595710038119784,567245862637950685594807562069448054,11098592596102721767379180315834132978034172165337971739069371225469,38067225435891838160488710591369944214869382,51297048954964733544243685915141907425821370901926183700003741768043585782243497356,2529427459355003072871142133728968144494813825045907,69909260629505039838295317288342,372869223916704931381524571949421827481,12359265342473867082544087313802213946421320527483727779226,297767842154857184562441458645072876957,51304740085845208646929783377734732904441591527713388653379266907126482786028983719,570911811031784087508575155484431784,169771786694045949694707120557533345759162259504611422803379,266530984253918915104137694902042498484,570911811031784087796875900380321208,570911811031785120832558426624693691,2967432401262328474184832146917868686906813,567244535244654301776144273539667390,570911811031785120832488057880516033,2439272291520546181833897151003737662166466,570911811031784087796805531636143557,169727544829688739338304339096919094338902325169313791710662,28200909084986630548559760850029813720127692814828062750179901966497484985262589834091261171147,570977825789833797331625842996745679,303082401695424491688854906256226358737,8533845291507447745933612499,4763902791749539125270043694548,169727556802310152353063703477496813782438629804833744459225,4446990141692481774895867893213,70581019604872646303198287336927,169727562788620858860443385667785673504206782122593720833505,4446961123782957737723094504930,2603980011265027247874289103612081790124677924918758,93319105800649903660095609490057964486009644232054775473351686413719021,121299558289064219550186478889226458296523298943732383599433500138931454541645941872138344548025501998823806461,3442886326381172515539210990221062283482340506105717003868493101198734903249531351819458047]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4368257999072739833290497222004745303120311899297687748397749085648996207043994568637211885242540728336656515939188452780058480365190030004774366898992999797596818375856337479005766834931709178415723510468289673937482353849278204863887339095260088133616071857650175650347748879434565664671372039383887195904763166221396531562227351838097101219831210320405835069160647290190040603559178240991777274119350419046588325915230395359340037038595810507074874763637320254436949657049066968283103231471922220218544720678880117161022556754396725624624144611286177058439012993014530013227389734343655373576151226938390696951027469525956299911088620381759001118675897782121793464236095804176547517668234944348962443850316081542384713091209819475425575939968560957061396367780638404828746032924016163119643131304729777784230860403252188052386655964126012301949118709039853447519696459640434152424082183400853742761090450362586164429778334987486373307168548627458910354918736856469340594400215496276174163886327563566012189480673678273358812620645423033588320475256825271642138716352307903474460852137931637387133909489860700934151864340276597462459239735822959948052042029395981013004042513382644446501480858240025644269221716158560985784365215146244765886728235023986489248736859541288708784388448253420966155227729898544612572586025978800901979150970430989327958466213865483410733378704182721902044196091788443941181735974192927761996521694500535736002037132222508153600719407096787011330131560876935670645909551969794784981452512210386485660710624567700507735798277031591252225999032828825351648754955856718461819850135097122643908467138641785812301248031675815895977592371729169496181963839520303200102274560858887347650557398819540368994721013874876085312728100379924595756329734882457837570241586553781605230470869985688547922178446597158611546223833436123576506183923952284025929218925090484222338273878371649891527394336075170301544341305882913721129653482980618402306874208452919779567665428287570657468109119050722471547141058001239078430545634970915400419165931299413185833295243568839421215997589904279459439689351589587562228417942870721123503450870096956968389200878891612138534113735877720681775770758979280556391123382484602217843501002784380310416781946686608648300300131523665095041787842529437965950127540708462246050576229094976252464907647257278735182455897020470896302170995150771078111512168470554111123209016682146110763778546435195614632477229944033932924521353575657263358129469616794202389042480161695163208581492400244768228138418791741773745493791623684779527211691526605189364676518204431444229786713081055771416890941903061326855109615193045213034072859581485459200802206714330273336059366835045623154755794076967258309777062479381403253447843843558060386266890932692072959967965903729886942363617265681942785125762659838492155823288999782795505247024986843812915448882273469047219348505001914895794562912963295903412951836417550564727601529209736282807674760340521600151788656550208986399068069515655970560548834159741675786871690984643040470296435698830562093718704509805062446239826266929261645987563864901859893115212331547128427998138622319650309091953451306647766602932311850919002667146382753838386693168391290633505283141867809497779268398528797580410602576391617958551968213078778009104919927027186275840619856630307627526628091931030945657294510907798132009466745811116539987031512072023783040313325334093536644031899949751864476249899940623189104575595942049189508956028601250742565787731628383850144131576459964528326686637456930904081526)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28200909084986563847793231670068585859507086208691267866150375781531013724902889400819481941508,420226988695445593516060241667119911311842750941617140650188032994084218754461083997709,297762730888598233683335595109912679950,739762819875520476223252466414015841725315239415142382068706003759797048847,11419114134967865321017102849302295969125111314,82950254386465388151356830458272671263533446567449,52141846325035757500506058237984444267492533044336815061947693129739021509388768800,77833928138352648089725849784424674114069714441764,1392033864445376790408959892089905045477582569820326486567889579379558840891853939734957524092110236926685286985337026763544212903695,112491940957224730096798499366592459399173288020011601360492307,528804409455347000355622547974362900,7880733741073656191928866582,291119349327285688964126331932235634458,271180767418438420582623331999615293212,91502378253558674007511026851536985221540455978589593969249418379106081,8609122225337674333951574607970674652257195826,8615833542823565050775148350,2480459036722801457340908011232821458259141770450751,123125231877737224009,8369199392813455729671116625,8451637450077722649916708698,69909260629505039908664060516190,24015403003335005581428613681813346,49983776694267837962003052808898025328976991566852881620705318047080963659043379043,320709557613929532589255295683715988437328501336725578860125145095841378684961040669841180135647623311411064379076624610914357544166201207,93546855044315597540702737833491699019317717768056,11107083394542825270492648940867876836627978106,69907498015659915682935819310975,69235817621356081910089396623235,70580937397031036222988394534791,70580937397474190655024633321353,70580937397621764607614309734287,4542522855228540067276508693937036466064,528804429267223776993679060678842257,896850608443695929128873394165444368976815542605338932625924593576,1807715524806556623569712538094175615588266,36961719940942537676195388372331602817161134,766329988865945770550812993391944846156845737807976369,1390407900146198356336613260520079419589337682110453800283248573,3544345608081178682985562085576994410857141829903150522952383205987889269200115377119533001,20721134342616109880770408659570992525087147324533217234,578199712603116866558250497722914771,559496259104379216968107783702598391544591168555710265973696206810,3442486681920069519615784455109480689127248054880439953477722566292169157250347955470309345,11169723907905099599830289845713582045432290033591383608397259708386,4391782523769341850012572202954376976356,2604344396587716347756015595432078833941002851882982,500318197145085166625467154436582145031787250869184659507820212547246303385580,11390222723029484770586518709892174315861589836867617555587547633650,794038388047772073475624917533665857079902841361125068494572430921916767771629569907345661716238393486744141309434788625417296139771338175149594525505478952743606271]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 58306787402517834608661937869556013969305313954474345348950969572386707657903202377096720018727819426753963488095174073066831616862953434545205302224956310840131830762481736902719252925778629221103568394997874635091477645046723344889359506079340269011108704708382695603157661047168488837468501081701906424231226144236419895579745195476943602920095993794447221850243574771636358267636574674153590701079420222956848239143748297829186017275602094519636633892297168763881641902320847597536361127701071548790659896387384409699875611992179771471800391183435495513879359659214675756970954563314287901894823334402595809693557009966541834828954018930184959459634693848252355538814140229955795124426638183330604276646174321225478194357928006187011382301091502820153065243602728850335330999103497575551344062991567272040977593812023142625582958658406357006230028200975937381516451729607984853684583810162391312079026326621351976081946270220373012514156563177716164915132690667817801774646002173869475295436063260167611671528636350678769856485546310344070028163869543619121198357523119626917021508370018839698970174282858947989596007051096663412995999659424543796080568755858541224268199352663093684077517250183012782820360910027177193157005190312201115924754730954290058016092033679433748708382660515337743803089262549144094218951893394697857999850136065426449104077687746149444289753267599924086130868954266431835327955869367500028776430712104780283794405326649191292899839530716387390368600280781754624755418351419362034878128468689592098925876837928547679776337436537072066812445445378464596268795873395158892445798542535338348431455723577892763220479998329330374717154781602044027078092435114087499220765873708357969428822466163252243800445998828432637530505802392991628971935987637321288899478426051599288113338136044699405453524987011129529241400175511538033630173073825070688541764971579182227607522257022535515951201319973815888058598883450980401786258506373554645885011327348451239836329132272184015029704729513394927298621039171978643470832240297088251771575738382640153435273222559533319951105234572623848687920769560090066472553014996687741237291490554835379383199176199279729053199392504303357052681462956732673860319385791221528051810868200781182360466953962508248498147509041258872746977663520177383165088875849060943909121336552200408105664979855067422641075515697405551618307748574255097373070048704503765879671314750532784496522106112119371038469245131452021214956894664512722939674970874878592981448194708374028142754566246694316616488971543871902233616230958818883952543994403550754453939237949624606854790141748699459932960668992729099331074763601781960335734606172693008974461568153871182506266991780307728891145460130747830731876102490851325333005344309880984555351743331737712189245075521913026862318474504193065905738422865503000116824521735815705992270235965310883831681881973529557109502845833870647880219430656455741720130034295663498863195304961786497041110665010861163704497528887608104749)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40242836255903469238386615511423122,12359265342473867082534118103833827077374541974531625195667,38385009171417404344556238740371870933019788428586254726609752325164103845388566425021662524790197237759134324633748287839056483686606,8615837084598515163938789583,554506273035526762797588609878530257,39017177861676950116531849519788967355596535698157370032710005977727409601477962839615420577736510484076455795197294072752362695530710,8451637450077652281172531421,559878120757253355600389289494288609,38389253470027302677577194637491411755749208700663310907377631707485566611391706598636818902256567175537005408636333553063330041665773,2528404746543126057452895190141308630528548189346030,4460255267960564164070891981289903288219160635390409547373622121661773554680840103045723725960194611435991557938231089497242704115,36161328076732662143191271655862567708214950476906740653609244810846834561708968667741993653976303442974403536170299458435773234256117,4746592982953997925204112000794914129662913780625753886069206316632472971966430835112596082840578166498295386609294007193447799042,4601143073355558255924246935057416067332,570896480361783624690214555511232775,6100823422164700608531797740872492078636985996596164740770734958148516197800200,37212167762996407835445112244949167908133131,297767842768886324823196555219233151244,8151539913789796376506341647,297767274564311812705121484557294508305,39516258406618848123281152818675698989373039338111478709565525103390526344153775671620362685362312332472246901433597780348831965223191,300311398212020552837073151091730999250221488338676878891177947099394130277923994820297927659879924909174678752560041212635630755159054620,2744207168237604954179054179958369447319838,12163225639456806666106807687321028589210034975736367388960,93417811375653534528236468852964126029007817058803395529897618838878886779637533324332954044938485428039566567604227486626702514552624486795,794042425079729300707411219396630520401153021200075045830943327057604807236637209789343608530517809664135245044927182483430101989644581423872787561961540339279960575]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 840099329669624589851436878163578061482494492982713692692830524313718645835206738278978425244280204098241934875199048213140622637104107739638767002723890425097677461424810411712274194355520212392676831492476063837853735989455635320118455339377310359374578887090634205607761756998569313573295682905894041633246923224419490557446682637841619436850548636800899776482293080540067229550918773950639505204105451728680490843230507898135686718723618269401011182499570600300126578413121492613427778612709681843024774415350242820551752607450086804798720703026555945410508156477285417872655784389709981147103465454430690842933667635613059391864491307291878375848955403471155424597840970360670919575039117314872026594884189973298419730284004666813341283197575294433253894842010680801796232617967798392131494780830901770200562157635422423173404584185088892064141357596072535931940635883058086288322305540662642377333905565236832553098806604573078681033744614482956743556735509580126446094273865034875097437996539507849243155865424667061755657170362197428564043878180648928224410931081244442232372524741277895591512633418037635905722325481917606125264498124862104650595886852833702377947541948289320895692872812500752326111522205153166635015392734295694252187888055061380334275066538629665756703082022878037879319650577949869853897687985378770371741459154777354398969137855114328352833801215313067714265253792605447853896566112866570058018093406837795330276524707133130779952570094467953395872494727283714284614261860616532378446948424710952207242071091708392751146675492139164000274480402563253563057977720999892111783989214871727254392908906079791894674673320134186475393638871086975653139346843382415398487455134383131545251443299287637609197664172286098654097996471511604140285540021315018018291102339536594460838056010117573622095887186505854536479013554054781567738112056434248383944850897883363246620466097662348411739584326039473516615701331801835810587454054201245185944517668801379966575345425513149627565778285660857028163114816910698082242641831736406293759068810339110181106916819520481587335945750937171898270094916479524883836112760495072664211633816433676538780802606793374530824356591622475228838263520543026299546074308135320555503534250294227508794787303584329949190836395580012454070476331678002680367794199290374685858573483377882841298921969524614536859293701644639917873367034773391586969817868230867322149059160837957185789990582405780642768691566069176204163358129099179755492209408248935868527815251242425529359988694771546650925270402340447373806838848973337634766925507730354772600188210942812448328495547550265516084408988775595774963533267184928044372690589721511157041877351775550401021823138752479071018503091136879327684069950871929695276882179469241717353533620149148661737018577942793405295334879665094663791486168916853675253063601)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2439314165528827620513425747496708022999561,2439314162932590058354257566241443509443096,313496019306613392356845633849550347410302386786713258900368048414558903982769064490898738422522767010440302882168438055211952220760283771,320628124298919755277671586435567677896632358417692256167660293359546512475883406209182079569935329985749556832887418450352606501610297981,2593394958235902485826232025192756075585362725109654880232603425463072278681133318222126136044225806211238432894858775407882556197462513654398,13611588958087833904898839530661381055053977757983681061938592305330265177282455259092668798302411299575251244449958456638276133868908303627944303231,13836354853710585345558314531206489029067876824255558984800451606423291942477478383741330837722982721498758783490699733486748388117817060169997195904,111506211742852800340734799743943651668407586225125018002603306876649771394762005064282437549189492810002211836282336337170670538130848537331224004369025,112938320133807362408865570236305726297502367120268858848002246850191829930689050182043868214582075878755724760588143868237203087869673396792055235189378,13786406876905529469856208975529798368175899253972919446386705095069285994656362133819405940073966849960201552592757227520421220506948447605096553093,39516258406618696791255963944496559634582097344071862013817807490570354870082507830944577482415555683475601752731340287344010669955718,319628721051659453179083837069068149111044986457178621044047575011155796248991283918075489186748699022085769470113885082713735705969924743,21038361724234447417420889907517075158497057417822415662748591196257577908635276527555037580744473263225508681400410685436875312350842834145876616,313496019306615045087549831747540607303663377105043716118979178396759504727710118508758972162416903232164871621635402669660485668822948492,36161328076732510811166082818381646501454145046087443148200934377831750087706923498380693363972331675096750525106306269363491850787470,21452395112537973355950485426402492442573675209160656881193021640478644644900720600933892583605317265034535842607752861300406648378571949118429839,4594201648685259408,570911811031785120832593610996783978,93417811292459226456311406092843049843143930970383423794052189199796930356531817629680613645572309807667839042611861852184745030583807220694,2989183882505584794478062296932557248568281,1430437756765653671836083581432570481700619677872687344978387949856758840875906787327478900676402121734176119640915085889550430318314782390179537013021690,3398722237116013727166983536866532738447617853916850531128500642886468353608359429256879102,49977945474373227385092487093227455108194189284115781665336212635092476652503014399]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 50480218424865186496130868369031256692489030091150567099995385200605298814462545210496543016457439649070345862445604248659507382814937906872083465606500900464222611857503280308878034621351537107657911834571812949226707897315414478165238903403550297561854776307747880616731305888668629387964738233460615865124098935240190623430958039913243909763167993351002796726104447109998134171266812190473423568523612638753418141525142728300953594216188540031416472628700549808310176262983299242013501085558655070934036999230688686318018555052498546974937490868088653546231170252385635042919774214408929576246056916529069887441259818294586984861305206148129002659793715748726267921054979250040579930653461360490588876449481331701461751305627992715127959305674855705616959896173015636891681889670539745604720554162348485818873599076217949221322736029350253756062079302028784437039458006902644431401372228053374744319683058302274489634949849567968041096660107782869723607595018312976687557936147638727940120824289447864172365240403283410780344594353547355423264643472344112771089306785148555427476509384035838051587895496422507158828118016160527900874011423542818696993619943500633505609503598705390377426101007123901420952630524120082452281398071230357900434917091179888710261974410645660980765768476994799901160189223522373256413561655321334653920219837273531122108064631086609971718976262187965054933694657056033440220784254810693915774135878202867459543101405055390905453683509647037960452650237476962750035088647548592205073688078072727895382514451959950050344942882206679945367871640004951100295728803234904134655202497245237169265152241956334456829140800403678476729150740962157490898260503255237606336346273903223887212961521331767218986996546583199858038353557400871893490636941052957036741136879967275766522960176562966034655784556012501906762846424127905223832598204822134582703889384547874640501614530851268437934150701231774750979389852065483880841210490028891971037146690917607162134390684300829647514760917852292351567620926654489919799220367427108900496571718311769216434863902245521920100592311638587546693655216526416792755526162869392610227409723720191423424102978669971905916926773643208385573923491965434779646347607845084947974391609016341228929898326494527688195644830181104363256667372576023306270032097405751237972264434663117185197081577159803190789500152210273311067278100008498577988511797679595231211401786241344147895789855625594391109096914441742146980235646408794369593297898967199872629107258722834873271747341460640471949485968872662748331423024137635973533835990873980321407706022298089286146372606389296308073221573363771053440849870449469117065513974943157184701941776768397361393451709635470569281934873358201920295319184479029442775988647148032156228116915273639488647815369259143687571526628259802657937539987335842224641778996082380337980558576278947818951048961691332691583137476513060)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1392033864445376790408959855391686897447405264388025207806880459421028359122686270960861542619139513917781865757185254309355818425402,38385009171417404328547970957366181483580031017318528851148251821342586750943988789095191717531273209819648515588319589668414539537467,38629004104500036036190871405570772849482437479951600709763254024436673426030883843922709465268437492692218942152923103989364265425980,12359546699077296040246438521967547564578769761997606886461,21038362097420704922946552773935517770994385525020185177671564571406331009348335944903893191089268301057833372680950795928266290660119009093065803,536331471165348278983293135086525517,1038482426398829167844469,536106215561946001923035926271990903,362235157135993127840170233060392803448,36347989610424589054654002088647801,291119349317379750798204060474693229690,297767842471780715394705284837880634491,1050918240397635589228058185174552110177405,38944762012251705233224636356893823,93546141218987520819191039232415142353119843458176,307408744990637684567799738268272416008343166265862849072707261970507815168861251991146650184768709816692499473711651582646625807972277378,126764632968600558723,26773998929514030035176186486004869,29856964820279730287415812930641030,165362955627686440689969849265161775354627511025486430051466,4331965722258202630602662773142931479691,1444351365080431463379802123663528912675572673563105197297061527022133163031039612763556100482190114074300007485210718391435942499763231313623212710009997,4912451969686253803995791793296,8533844848983805534306933906,2651891302186575076181086879913486624512410958638462805091947767599841216576936570766066402755721153395063536037091135738985150860845859839125,2626893819353180295525883876179864379566637127859107295697175940992063702501615635012981369944073067915157486760728557451709481940021745392795,323717188872437635378217710661804368239656431387123353156287137676574319390990936949513109974833837830739157088426805852464316739213171872,334986226591500882459766915170939182241,323717188867020364113968856633315816526496541442636693860058735980242465114018652019139807780764526505829251161096600627716992848999062694,13786419080169242847146063692804269106188371843335905082743979196949277044489333371381563196762834452801296856631360001556517730043574196849690647719,40242836246231619959664590447877289,21724292803138792159223011752981978891723899913374869975668583067080724980888746264176271143810482141608749308473063500571436534884563044517649584,765283548991255468918995564409393020782578804256477737935805594366016525254112965714466464123600745413245672104110045119624833382015126848249012,6269202833709551186438159452881940313803798143256746950215571721924351924087105175506676490602754826128761790346374919794063294158622562550710115521,2651891256759154807705656220580748631512127561535881836206521587457626647130863034965296074403734055626293749009032744399902246243958631013573,21449920371277192257009131317714423877883893396300603517686195455955343157414667978226584907680111877807780551953996662347180537480734390142213318,36722161153980922201277072979485267897457863,1411860555777140031013827814063168434910027272605280718329569552171581948756259794903462508890330690629421461654212689689524398965710702461030372089109708,4333296491816156267204589899934207155412,51588752504324579094974155320831886990561710293238150693966046710952403379946930564116163628540524846516122171598086844302716623926455834747198920843841833807358219318828252,1655301149071541764606493035640075980241341581257776361,2619072716687818364877638497029894700997793348087147449320999514910660003489275736798501245691447452537185571701133639342478370349178889018626,11403546978447501645503583487036252131080828493271680026922356520245592332998947567532156870686240505552356099035318241470862734118722868,424073283318829520452942733347994726219864356254376677850731043701316853295435998213468152014189771870438855143578046250915149060932661165640518522361716082,39139175329457977939168894828560507555741254689659699239206393079820430295536613340693197965841711295842757860139312789101134424939892,429101210743105852289729872384651129799522190037937073702765057760794534058045816728156269323812666500257947856639275990219448669618959400013057107937041801,323754065390200183208509536615681651659721056716774433842423688551756179716160616253915266724434922910972147618475526937787624797969161627,11943118056428484052639861830467986012911546116859131627249150230607104392577893861938700649199881699384241645239622373377613261767359639136982477529514352029,208782743998293293756001751950808731569014426909781987161128880859470307543640039884749427760047352248386258208494083361498440542848024681889,323753438766849311904351271894076035322804080081995398907877700023370960811745052182524459690219143375427497608061849660580391449809493418,765278710107814892451491869887285921636761405098359565308962520078336621594525846319597245916482893856436130214094357149954562761451923558211010,11419370053895838861995490939502920824040463818,11010178381725551038460144660317675635588444486701069475275,35981706056431666090245323666753498179018188,323717188867020364113968856633315816526496541442636693617195478961095927972486168842113637329001746052437786548180704896408798500080426448,21724295036078252403994806811190851976900866507299050518463076185262397614763352024377723474102995000220090834986022361952761010310691687640440275,1439479789052601573128751373903170962526040620567614180774180465371170111325210088325335344148071360201782386171204258589428907038999591739258035574513108,21724295036078130395695623855811276067679743586518807459939254185078238522765977937035507399954099247690929728277702894596685021489512147461447127,36460823629056347446801755114017427820748255,440671710543413581834061437624512563071250339948641062888696180186940066411932440127566814157154866422308819555894814799510832087904007237870734338115629373879767126831270043131,1458062080079577146657366593013273240184039756503482235484449285293630811323460062803150069154696985615365287987085734576377877799852889294682785283415551]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 80373937993102643391142089447114983397137835216083713779317504406866838327366146783545395454598272717554435687043019580760094834820623929238602306533188616668699179146271698887756482938701557116692586456331356403467879096223070152228585298216326543724470594466788718794552654136670329325931847978971119151525725718587164481607624301499453109823570739899224594239004150390075679521991960417350070664350256240760536348395572375228913779048287670344583457533050568216741699602123300154246846146903034057732372777370619108761421921429735836268042177019503246803211911542146833826370553631329712714696040229358094505754603120194404688847886495886989062812947126978015838156111303279206637145224363691850980827716709401967638035711649688952643197151280454715280034370127964549174267933324582535224207435504462030140265254197397002255744389693727111155081985013861476645021043693421650636025579380358209368120874298110931634728588572164939227974359336223173484530291888870101456459598706515236076585085251711337181272514267896756960170919832487115873475395252189733396503312949341560401780770296858768218700642004681998487536147044319265802056039690414758601956626501586159784594345644928371611703847983284310786283189374607363601128568147735910546763337259605894588158823159726888749150496085030141359622247969799699701679495684860996475337906214471150239468508611994936578159574770288179310674648016538858416832852171724445382625098359998923018899126418956800600533938540556659060320704999446833293330522463783637976538203827016340437437912382389581341954747981063849856000875206226204542599397790779065089110075729961151818831554928713909300582488962509665206623975580320678115857482555554197975285430198273717545273229073336856114618019642657505610187176602192171307903606581923013405763444619532045170109820397253675337288816905645271933822092352138813079459590971590372880777049999900233906392733738779527993611834565531433010819018892168535394030148958432524348061030988202628922889834759904985911211361514608660377306645595850985565507204054779562725644139283888898281679937764436857698912521380419808674901810062565993050374055860888582072553719554355877282488730982637820063346300185927117277858763507803526935540473063931443427695445761137353465240732162772933354004480931182115990611891398395613446632816686912954848669078932135393086753734996171916171604820996495516750139640849267356082983211713399760157902924649326695331627466935842697907098675550166528581365674697198264582957287817914161004836833584414552057336547574919463209378435761119290301166105361409674418343757867741967936776357008866491708210599026453665953421504393832778258477476181586701646269490301840223639108947282021299650811329739392473139895544609482781734554580443541952394439047202132384053886869981510140417129227708759999907953426197155590736753077787115940709934795805469481606211930700449866767741514470258308094753171020535513857531094638850649452966949529892026341859600613956352927695068220495950489800106874384157525333782350882215562788)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [308362720816275668662080293697510355351399491879948779697328784123128175969483902322946799806346954079101261089572567961416873800202558996,308398721175832145468159444395165366657050097058139021060939454222517700534431818545952600146194338680394360573920490125413008382730804757,1661570917735331283833828895261812817061695404339005250218283147753905585591622341416242251132629422782532847184497692436882970620889059960135190,2518292438963303913053631405177841605237209593603201399324775499879357665795484781225459810139138407125105161285966970034686540338442954448407,1685959578284674973141497623619571928825356327328575337334370311500978802301151760323432142562812953807218995083883681678253657930883499689090584,2593092865763574318282789978944495571230190142561043108196511376054604015616124004384091488482664079592545289552394552925523825808479055093273,113142832094343511055829645579028016312173939191524556538165520465830393852884252861724307419760257189586496600913953914728151023386999995408097810161178,310488515596327333077602010106724218561334580919094678523444346728181907989580612245545305335767901930081301498316631534343368153172647451,11403541431075696595819380523743175033411343339506883144579051290840780738813915460908778556365657613766838168895513649061187556701478428,316539656464602898941725125193071626291269250302921860496407918605828431746684972312687397187280788162950564680861642289757161813142773277,307408744990637684507268403693828714786936713412214994639629542616980333945441802937482225628611676050168177469640107529025115876038385182,93417856847441933479965355925800977457814147016881602780547952027262793536879764081577830614587221389676414888523472099836315737699377061407,202828481168863682108621691316590198423589396883031477611302913147782510495415084096861270672600201119312491631495550831866925086306413420064,20696204477483227522488361036074670533693183674667039299169427340112858245102058500946105578330165677278874934953072069460378521947065792707272226,20696204477483227522488278404078571752618314685253535202789448789527487709949647919846696277606261138360646786301767105049772573045562664787484195,20836505516815931140437446537731255099197832066682468903808764812122777917179969595890625822139270781452729540231694009586189981116355905245519396,11403630158538325269949370839461776423591931586383941301419611634633010771638181736300848069918423629739699020771647083578017603343457831,2967432401262328458466435182585465026747948,323717188867020364224934759139144451139620165624468373720775264580819180930879433453212585752675209401572369358504940970262792259607043638,297767842768954025997260547760104414775,40242836246231619887554211526123070,297767842154857184562405401256725061183,196734181878692968323995854476166864448,11010205320123730321662732990636512262117062784849701609077,323717188867020364113968856633315816526496541442636694224309153272566665911417759548549602776215808828105411395811427453761546324975656794,323717188881237612434753500011052264820188679469319076295907649267691564153683826842450886610458756600112646960317940066941427684959428459,177965412741221769413234323339671125007553989763243791099743749096735493012881922052082659783975685516792790530172849951201532729699548172778337312687,1458062060510723405347320048984721303393458185543743014657801209983202867856773345153896981768865925881416499012736319406646739877282961570648553188073471]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 34908414234281991869942148346924774878959539835120643539216061943865053961264462617842598860589673085825602754729054841441586636660147630497194421819215013398707940100838462013881332283137810148781209680413165078154698643079177435111077695357179786090851159137694015777625193909083422147419458513210673282559246134635398694017932113924789411093585299237042190214778616438019056909601218708209550145057672619515805279870621135189735432150273095717723941669073984936676067696343107453783243641428285693213970648159246254839236943042820443678154842476532338041114810307491093630746597827555143812978752222682324554030544132711657483097085387995569355865956462919168501841744798008940238080747731985916839511888228886741364430118419624975235950360841096562716549145364794910379727787623868107616773798778919898156656568360820723721790262592089224445238977409696994620603292577124219966402024882809300013972093194468796414359939716779304307136009738314915201669211576523466127940125842736210806410078472786729455911375076083053965817322031544765392589745436388457634798313468883751844734641641629784694731963436236920445709415967868911982790990464066744476380015118069161349380070025521551382345690790320552458845162103713097483716325178211629022946376584777810339929331730041124574131617753558314885842687986669938101372480101138368934776198908429448266828451176520080623812969768705747174733128508406763787356959354641546105066517514939139983288609157079612804410084466046014843384282300354130998387606904238462759401658640893035493568392211976441668537842098649512704314787331638541850406852404707422660907711850556028922691064532999691775438689570153386546829275716079780234517558063253332043801662432967257025974654443248462105954026188017757061556922234007835263654431101108234133108909424808320523940970767946908018512891459707548226924382252169861443121940734834516575148060666571512291344839028473183413502601973118874409679235167037924081289829751496112952881347973202365529365828436854122017383925325257041136424988078210135316849604041339967102429232119572145574460001632616309974294280680036548704482237800188066296499443570310822920558298274843413624961622674101102593551970650822100858687962965680069240457573287935741138274553130329478273124235713912762611059780132577053091286590952357362765933152139454991218692969652680012701969975892454583114336384189924551544886689368527670278058749822809863032641346394767180028607155139554415589783234358166994133459053659019940666528028246679460303175965010926312060013026156706187518420785597311802604090735894029112980717341654377798975049968774363638348718319151855024875413659794336376719518996448160809188336157720033471752567022328132618572100708381931310769658651831501785918720422084144314952857405856677924604271786556592561937096909276784582002030166098015567027602884955696930928077189592255035843833112609281767412878095922664306309832648577353)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [39516258406618696791255963944496559634582097344071862013817807490233352244528684043295501275221762157683384129660572246974635995930644,168444725962262550715282365817231194999743989313780913398770305738664575262626469078046983784140966652356412790189133369849504460420880813520997949464,21038361725188456530666294396463950503230475720859714010179905135731782153752152919033978124860186067569886055081801619599358128278014411422146594,2568159390165337819509385975038705463683722829324025349456615136261911365476682002022309830678979134239548892011213197957691854834211057934380,21038362841749119125632892719790137673773555771042942920201465083324122155746567939833818047519277882949234310965658492273663900621460822032490549,172346277544984257599402477105640861547098171092439678964393230899030324590966179594496026721073881612885301453959588269501035132227948352348878905399,313496019317446033976197561135993394678712810110732234096422073498976422332784210894546410869171487701963081741810154934182977755039244345,61956114658142119163457382370903975180110456426310413240167941557070504001,313496019320830640536403633962627201055840597834653666073199193341713824164589168545676324959796456459414424000229821939751097349557035079,1411866899197634865818887142192994529417894461301886802901377750595134496168236257268336875543791191650205287705523064655609327166332555327988358866640985,21040786598816563292940790431017131626733240903471499599914015009932587233636060174722092343603997410976805841493620758157051124207441389362978908,334986226650931677965757479439770067038,297767842154857184562405385863562272863,297767842154857184857697454617018769504,294727530658701816853314156280345896836409696354,2439314162932590055935668003170852045594724,36348613544293942338454814940209266,69691372300930018442830211555631,93418765395833762661721091776133229059391886671105791593426552306913651491922457788897328623826705999311769001238085812461960465683709010224,8589247504806682855256203569,93791043221401617059842122114402850803757136969978283237048535363078903339442713390676315273709240133625281507100132411759295930145345478963,69691375925493147428529279967541,38313243082525698025324901408893797280096566,38313243082525767351176026633343068502335799,94535371519150822404240962827266382000370857184548369158134709845488487550569138376757929819671082258792114458466929741272554497058344640825,783579138595069925109439774461477425620829924774847080549813002653475696828499806262000296973475932011747199961096113517281952257296294731686202,94535371519136605155920178183888645552077165046521686775455997675183548333511170454066576911796571734353027864208113398875260873687177470268,1392033864445235563766747361226595033032077057058299175053879856812507440734799437010821439965932202930141027139333441183041122836919,570911791224741243513593725497483705,21449920370959178118201159543005769961030730351372087679168644602664245694621725759220259928471647764933117817277107579603043217137270407485825468,93418174839370272481122520450539320055707724337500233147502573596126817222500865653084626093598001066414750881689280721192389468819885760959,1685960323657969767659782697221873118914880836046005536963613446573970268314762377636587788238415501513874532968537395966107155422059006615724483,7593150061665866332529920029787025582763369386133146447140717295373424936685686743770635342583693186367087089275305485604447426541167865049094150007349080859082,308362720816275668601558812179848435281338886286128188892726304603693249887515323654025371165327238579968948122069337537137893207091290571,20416450880907594644102634138992649100005243385418169319951251075226898478512289786522466114280595621633971406495177674982690509543787028260430314,51588688916114615369779669190337511028991206132915035971331959076953660350124694967000690712870068220460042627213813518408972589468757036968019748153921125360710714384294399]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 26148687192282150982414908356087028732901799022014271252561305286564941780928155996786563404510807920548784140081532678521429980524813966522157675067546014532259441950371114760931319430590644718357090096549506096595157239826045399481674589005738792376067958752351656544244533047167177805346425323885182796443521493967446311184021621375869536185547148298316031882591889937562257628127430847133817645685901310134616673108492204822342464193978112144960188568919824739485660136130969883472414379902167669546806239687152466952388278563469800669766747924483804785932374633127223104071065237287945291789558918952198195192596183874761986489554301856478326701717110551307130394760270839677185135117456735753199873790076456253435688257680230229110473911172420434436136305428158519799153609566685082570676126118434879551052990493663262525012276676260438579657006247739771040643385850671150531191196798933816940619995157625831196872748915868328914222879963037288203252597693505137507200291795374879270794679014158930237453495100818765433871065036360996030267953475638999946425581502833882937277752496083310489181096150159151460294691062273008442673068592483562307793091931887933050058306018473094449911069906712827206014461837545022131532671070406022506705873731978914703659291314970777780967820351840672195421052607546218971943243434163875773710601526936576687442853871344257870426881608782869193436215614055968262602508090963550514195146137871487436820709748155434119018894036433044194467674448859173402859550367691579559099265928199894097490625151122294304425446528356180835313957044891173090658086776060464025445738342643955191519992004297619960589933781731463901471345295043117187309314568093148654648225354665802479497893580404192542773359360723510807783830996862904238980700698370171031659953435677709946051290142688175470208476718457801211035872683350436160913876638034216457038907640661870392648178191256193925104372700103306834885484425443477911147138674228383577480529799009530252602315949853719689480916291439802917946661729158394227724706251716507337126505636884783608665114444034893760176770943362807359572010202284078232298464852059624915360805655040587105950579670035340611733863245622286973822670240503193570193164631414565730200637931485459829866403471630600837637459430194732860162675802950447046883716329076306877318440882392206608636767534157721750496810182275304847311956425234335707901767479599641588679492135070232283664554976759667463912871363673022703260765840691712236122966192436366973824497106993996160240912351065140419320736451055824157116369416347733343314373503010983423131293657176597226620114250286886403397971988564227043013213251643488491882381527100646483154705688104852929578091370529402493798377910058328278217862390307732398247643321638900709503548493740102557820004504041700606051459641351855490275299074395550243983057456446902766810129830078799714223297607242900414942540)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [169926008843412544404992089330693205996145815724184488132507313769365682907663729786039425564890639364591038648541268096298623899]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 412 s9 8704 (Replay.Compact.unpack 412 8704 43381060710947399230710935921200897299414917478523239506635512663073150690663560360026397314210349428232487333473232589087325387462754236717370258062827782747724340488406650332291013235475713238098568486648209345868078308321875064905458913267624019350484797241612174800834006386142018727738648354737516297428230497456939971759384046132718929401468369124627329402314086232913890767301984619325217609874051317658062572917020703558108176903879422206273249320407071422595775629453809292860256841863029296296533462044622336386677126436861182002799247043105532825946319589328945493863684755030335771023957502485241418931689932506759107667128659164793781293927923251770425502697833997969747166156581823320987512822206256470844229404015275495952919437322032536113478053054231435813233346487381948960717768084857101027703316492831119832252565123441015224167725915693632477439092658030075046827951851692685388493910409399094992687711027433553967881353004907322656769450486296618119873051792758903717315060103899231359214134239089557020499067249441500676933957808644054829775112248820972599829729034809905353541795118729286136422660491244295570074307236247927060540524736097671643932009658395326400971866235546337630873169188314873082371464795207921557062562509234278849329477766988459639841536823775176262108750488828068699098091761574603018869475098642702991465412858493259510457591782256286336880484628895132573147418781062672707323297198015280205087044985286508270423382362076675433349942073705520002996489654192055185269580318068576155845932679387330866563889910830683172805287069838455851125165375438661261460679151318755260934764213891451873064499057393649241445744276657604010605269861815661383296111339553487611979149531110887676622815708900633592890760369600467681598642242473607562053490373459797750050553531700391290249355390352708890692490569570373593944885380090999874643399652699993840167018306097602359519690409918923226209005106582849527247539766779818486889289806785346923893932265131417104475227073201781486276902842701482398037236026154592022080089113607886758780344517405354860435455653404258397842740309723919180256352492979410407516359507901640625150788768191545460829538326568912261886398317150483702576469340247783064400196572740470709035709531907950044284186214498996137521917842355078278012281812176651085181535807968351589955592163312494024008668176384422826658846655894393023574234577769890939841678664088269870291364689323646655563274126779640622476421386904145796)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496746553605064992345795894467209551863534084618715752 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 9115
  rw [show get s10 9115 = 3618503004345730155203496746553605064992345795894467209551863534084618715752 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496746553605064992345795894467209551863534084618715752)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b14 : f 14 = true)
    (b15 : f 15 = false)
    (b16 : f 16 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b24 : f 24 = false)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b33 : f 33 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496746553605064992345795894467209551863534084618715752 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496746553605064992345795894467209551863534084618715752 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=29 ∨ z.val=30 ∨ z.val=33 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=48 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=66 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b14,b15,b16,b20,b22,b23,b24,b26,b29,b32,b33,b48,b49,b51,b60,b61,b65,b67,b76,b77,b78,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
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
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j19.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j18.mp (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b14 b15 b16 b20 b22 b23 b24 b26 b29 b32 b33 b48 b49 b51 b60 b61 b65 b67 b76 b77 b78 b86 b90 b102 b113 b125
