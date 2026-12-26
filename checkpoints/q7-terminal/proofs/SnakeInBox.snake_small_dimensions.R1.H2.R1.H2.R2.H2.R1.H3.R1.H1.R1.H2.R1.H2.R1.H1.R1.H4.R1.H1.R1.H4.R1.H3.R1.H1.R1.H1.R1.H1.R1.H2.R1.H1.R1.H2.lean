import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 49393565744) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 51157071) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 44562194537) (leaf 68723570810925))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),⟨(monoC false 23 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 442166977231) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (leaf 130303738880045) (.fork (leaf 25841409253391) (leaf 70927023824959)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 397467017943) (leaf 4309325)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))))) :=
  ⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩⟩,⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799))) (.fork (leaf 16404059292234702979) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 931005867666333557036501762136) (leaf 49616787))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 68727732019293))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC false 15 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65426780774423) (.fork (leaf 125908377247941) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 141303419363561)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 689))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843434513) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (leaf 4260183) (.fork (leaf 415991325449) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 4489677) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 68725987057693))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),⟨(incC false 21 43 8 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 6 (by decide)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38118957065) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 125909316427875)))) (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 124807926014083))))) :=
  ⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 50198970428) (leaf 452503003883))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 85218258280467) (.fork (leaf 67627146567755) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 4424189))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 53420589164) (leaf 455724622579))) (.fork (leaf 42817151055) (.fork (leaf 123710025097375) (leaf 53598585)))) (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 48682785) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 99509627953203) (leaf 107213323526147))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC false 10 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 102815008776219) (leaf 4563499))) (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 97318390046765)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 435992208065) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 851768032564776548909739212824) (leaf 62125695672337))) (.fork (leaf 4309357) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (.fork (leaf 476933612333) (leaf 50976825)) (.fork (leaf 15976165094388424707) (leaf 43756789853))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC false 22 9 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 112707257344075))) (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 450892194535)))) (.fork (.fork (leaf 49993665) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4292987))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC false 17 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 52617515)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 57056031))) (.fork (.fork (leaf 15940131898786537499) (leaf 18143082831881)) (.fork (leaf 136901614280873) (leaf 846815668756404478286534066198))))) :=
  ⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(endC h 20 false (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 69827243728991) (leaf 55614063))) (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 4424177)))) (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 123709622493337))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 69826438291535) (leaf 16480603444543774819))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 4489697))) (.fork (leaf 54663675) (.fork (leaf 1252872095844639916863203786938) (leaf 412769706753)))) (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 453979579121))) (.fork (.fork (leaf 623) (leaf 53205321)) (.fork (leaf 141303419363505) (leaf 1064685864255900868649226977326))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC false 19 39 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 88] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 4227437) (leaf 461496689413))) (.fork (leaf 42686259806) (.fork (leaf 100617059377319) (leaf 58203051)))) (.fork (.fork (leaf 4334095) (.fork (leaf 891386950410734484999132217384) (leaf 4522423))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 69826975162455) (leaf 136905641205941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 68725718556701) (leaf 575))) (.fork (leaf 4530727) (.fork (leaf 52254933) (leaf 140203907735727)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 4292907))) (.fork (.fork (leaf 137997233119323) (leaf 4243795)) (.fork (leaf 1049843277800734667185862017064) (leaf 4276565))))) :=
  ⟨⟨⟨(monoC true 27 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 70926889607261) (leaf 688339998553290462583100424198))) (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 112713566101581))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 68727060930605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 45636067449))) (.fork (leaf 69823216672815) (.fork (leaf 443643552467) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 123709890896077))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 52232104501263) (leaf 4588017))) (.fork (leaf 57613155) (.fork (leaf 53332555767837) (leaf 136904298930329)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 129207986053219)) (.fork (leaf 448207512287) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 408071512821) (.fork (leaf 72020360519683) (leaf 4588027))) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 70927023825015) (leaf 52212482138)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 437334549187) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4227417))))) :=
  ⟨⟨⟨(incC false 16 33 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (leaf 138004481728715) (.fork (leaf 105015642808479) (leaf 124801482776611)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 58399683) (leaf 11545476112387))) (.fork (.fork (leaf 85214097530891) (leaf 132506789388457)) (.fork (leaf 655) (leaf 53959077))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 473577759523) (leaf 861672762837928402911926845516))) (.fork (leaf 583) (.fork (leaf 52615425) (leaf 1223161534422098876556561989742)))) (.fork (.fork (leaf 56908557) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC false 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4473315))) (.fork (leaf 4325725) (.fork (leaf 593) (leaf 138003407855771)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 419078710031))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 101716973658265) (leaf 665))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC false 23 46 9 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))) (.fork (leaf 69827243729007) (.fork (leaf 414380516099) (leaf 52883652708)))) (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 123710025162959))) (.fork (.fork (leaf 437603017411) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 69826572574767))))) :=
  ⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),⟨(incC false 20 40 7 (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 4227449) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 51138609226)) (.fork (leaf 4424165) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 434515632827))) (.fork (leaf 114912724033613) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005)))) (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 99517413531813))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 4301323) (leaf 141304358985975))) (.fork (leaf 54494462076) (.fork (leaf 668530540958600925356459376646) (leaf 645)))) (.fork (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 57645927))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 4497955) (leaf 4587977))))) :=
  ⟨⟨⟨(monoC true 30 9 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 129208120270947))) (.fork (leaf 54876693) (.fork (leaf 4210987) (leaf 137997233119347)))) (.fork (.fork (leaf 48934106603603) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 52822711))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 67627146567723))) (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 138001394393243)))) (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 49239909))) (.fork (.fork (leaf 58006419) (leaf 4440573)) (.fork (leaf 61026049810447) (leaf 4587989))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC false 13 2 (by decide))⟩⟩,⟨⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 639) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (leaf 48699171) (.fork (leaf 4530727) (leaf 4456961)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 448073278175))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC false 10 2 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384685) (.fork (leaf 4522491) (leaf 4309351))) (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 436126442177)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 822024830477183337389646970892) (leaf 123709622509769))) (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 461765157637))))) :=
  ⟨⟨⟨(endC h 21 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(incC true 3 7 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 114912858317001))) (.fork (.fork (leaf 58383297) (leaf 96214716899343)) (.fork (leaf 70927023743073) (leaf 85214231765019)))) (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 4210959) (leaf 101717107974313)) (.fork (leaf 653) (leaf 53942691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 4596271) (leaf 52435179))) (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 48588161060)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384743) (leaf 841863303177095435342177665044))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC false 30 10 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4325755))) (.fork (leaf 411158897403) (.fork (leaf 4596271) (leaf 4555235)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 123709890928845))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 15935627749403353115))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC false 18 36 5 (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (leaf 4473301) (.fork (leaf 414514750211) (leaf 118211393167559))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 123710025162911) (leaf 53582199))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 8 3 (by decide)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(incC false 20 40 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 1267728283084220674327277207680))) (.fork (leaf 51894441) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 46440415236) (leaf 4522465))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC false 27 10 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 58384669) (leaf 4407803))) (.fork (leaf 4309293) (.fork (leaf 4211047) (leaf 51541311568)))) (.fork (.fork (leaf 55433817) (.fork (leaf 24740957888517) (leaf 48317141))) (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 56351433) (leaf 5218911))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(incC false 8 17 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 54335955) (leaf 49436541))) (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 69826975162423))) (.fork (.fork (leaf 400554402529) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 4538755))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(monoC false 14 3 (by decide))⟩⟩,⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 3 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (leaf 55024167) (.fork (leaf 4309291) (leaf 4276563)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 50735906884) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (leaf 26941189365777) (.fork (leaf 4456919) (leaf 62129722466349)))) (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 681))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 55777923))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43085619283) (.fork (leaf 53746059) (leaf 4424141))) (.fork (leaf 99513654485043) (.fork (leaf 4440451) (leaf 52074687)))) (.fork (.fork (leaf 4473289) (.fork (leaf 16223910910703919227) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 137997098901611) (leaf 58384695))))) :=
  ⟨⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 103915459813421) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (leaf 66528037642343) (.fork (leaf 53401953) (leaf 66528306044981)))) (.fork (.fork (leaf 48502539) (.fork (leaf 16512158879041675419) (leaf 56498907))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC false 9 1 (by decide)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 70926889590897))) (.fork (leaf 4227433) (.fork (leaf 136904835899593) (leaf 55990941)))) (.fork (.fork (leaf 44025258081) (.fork (leaf 442032743119) (leaf 49076049))) (.fork (.fork (leaf 4260175) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),⟨(incC true 7 14 4 (by decide +kernel)),(monoC false 12 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 463107498759)) (.fork (leaf 124802288082979) (leaf 4456929))))) :=
  ⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (leaf 4243757) (.fork (leaf 4260119) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293))) (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 767577834835439091427274178582) (leaf 53188935))))) :=
  ⟨⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 851768033450251791294456725528))) (.fork (leaf 51517563) (.fork (leaf 901291679798411096616602468428) (leaf 16512123694669062235)))) (.fork (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 4325719) (leaf 96210421866511))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC false 25 9 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 6 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 416125559561) (leaf 54628696190))) (.fork (leaf 132506789404873) (.fork (leaf 55810695) (leaf 43354087511)))) (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 4538829))) (.fork (.fork (leaf 400420168417) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 51132995575837))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel)),⟨(incC false 21 43 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682))) (.fork (leaf 4407707) (.fork (leaf 133606166782051) (leaf 54893079)))) (.fork (.fork (leaf 4243755) (.fork (leaf 137997233119339) (leaf 4211027))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 140204578791547)) (.fork (leaf 4473299) (leaf 688339999733882083300511727622))))) :=
  ⟨⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 65428391780451) (leaf 50467438656))) (.fork (leaf 128108474425541) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 4972590) (.fork (leaf 432904823479) (leaf 130305886871629))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 112706183602245)) (.fork (leaf 467671458581) (leaf 51337317))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),⟨(incC true 1 2 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(monoC false 24 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 54155709) (leaf 727958915513773156287776047110)))) (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 49256295) (leaf 475188568873))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC false 13 3 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)))) (.fork (.fork (leaf 4555249) (.fork (leaf 123709622395033) (leaf 4407683))) (.fork (.fork (leaf 4424137) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 54712833))))) :=
  ⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 72019286777859))) (.fork (leaf 4555259) (.fork (leaf 52078248024) (leaf 42280214599)))) (.fork (.fork (leaf 4260151) (.fork (leaf 53385567) (leaf 67627683438643))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 43 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (leaf 7147429601283) (.fork (leaf 85214097530899) (leaf 132506789388489)))) (.fork (.fork (leaf 55974555) (.fork (leaf 4260111) (leaf 43891023967))) (.fork (.fork (leaf 441898509007) (leaf 49059663)) (.fork (leaf 57809787) (leaf 39058595863))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 3 (by decide +kernel)),(monoC false 12 2 (by decide))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 881482221023039860632889884708) (leaf 48722395174))) (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 409682322167)))) (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 139105067032699) (leaf 411293131515)) (.fork (leaf 124807791796355) (leaf 50064736314))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 52642485) (leaf 911196409186092210183895384112))) (.fork (leaf 57072417) (.fork (leaf 1163730740281207899548793618518) (leaf 136904835670185)))) (.fork (.fork (leaf 56154801) (.fork (leaf 44531361898505) (leaf 45099130993))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 57990033)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))))) :=
  ⟨⟨⟨(monoC true 14 5 (by decide)),⟨(incC true 0 1 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 24 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (leaf 127008828350631) (.fork (leaf 55630449) (leaf 66524279136309)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 123705863954585) (leaf 119311307448473)) (.fork (leaf 4243741) (leaf 4211019))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127008827564131) (.fork (leaf 46574649350) (leaf 4538849))) (.fork (leaf 447939044063) (.fork (leaf 123709085556937) (leaf 4440571)))) (.fork (.fork (leaf 412903940865) (.fork (leaf 4260199) (leaf 51675545682))) (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 767577834835439091427274276902) (leaf 53221707))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC false 19 39 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130306155323469) (.fork (leaf 67627817787491) (leaf 141304224686305))) (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 404984128237) (.fork (leaf 1242968575382764907675556167798) (leaf 58219437))) (.fork (.fork (leaf 50960439) (leaf 649)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC false 14 29 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(monoC false 22 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4407755) (leaf 112706183602251))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 133606435217507)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 138005018534011) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 50870140998))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 53025075) (leaf 4260209))) (.fork (leaf 112707257475149) (.fork (leaf 141304358904033) (leaf 62125695688749)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 4260135) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel)),⟨(monoC true 2 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 4260223) (leaf 643))) (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 57629541)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 29139004465157)) (.fork (leaf 47380054034) (leaf 125909316690019))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737))) (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 72020360585219)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 70927023824991) (leaf 52480950366))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))))) :=
  ⟨⟨⟨(monoC true 12 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 423642669853) (leaf 1129071441495734758279226654792))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 56515293)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 123709085573321))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 85218258296859) (leaf 101715631349911))))) :=
  ⟨⟨⟨(monoC true 26 7 (by decide)),⟨(incC false 26 53 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 657) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 4227381)) (.fork (leaf 138003542139035) (leaf 112705378295877)))) (.fork (.fork (leaf 56924943) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 49393565744) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 51157071) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 44562194537) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 442166977231) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (leaf 130303738880045) (.fork (leaf 25841409253391) (leaf 70927023824959)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 397467017943) (leaf 4309325)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799))) (.fork (leaf 16404059292234702979) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 931005867666333557036501762136) (leaf 49616787))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 65426780774423) (.fork (leaf 125908377247941) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 141303419363561)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 59930162339885) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434513) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (leaf 4260183) (.fork (leaf 415991325449) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 4489677) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 38118957065) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 125909316427875)))) (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 50198970428) (leaf 452503003883))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 85218258280467) (.fork (leaf 67627146567755) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 53420589164) (leaf 455724622579))) (.fork (leaf 42817151055) (.fork (leaf 123710025097375) (leaf 53598585)))) (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 48682785) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 99509627953203) (leaf 107213323526147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 102815008776219) (leaf 4563499))) (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 97318390046765)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 435992208065) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 851768032564776548909739212824) (leaf 62125695672337))) (.fork (leaf 4309357) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (.fork (leaf 476933612333) (leaf 50976825)) (.fork (leaf 15976165094388424707) (leaf 43756789853)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 112707257344075))) (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 450892194535)))) (.fork (.fork (leaf 49993665) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4292987))))) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 52617515)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 57056031))) (.fork (.fork (leaf 15940131898786537499) (leaf 18143082831881)) (.fork (leaf 136901614280873) (leaf 846815668756404478286534066198))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 69827243728991) (leaf 55614063))) (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 4424177)))) (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 123709622493337))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 69826438291535) (leaf 16480603444543774819))))) (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 56548065) (leaf 4489697))) (.fork (leaf 54663675) (.fork (leaf 1252872095844639916863203786938) (leaf 412769706753)))) (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 453979579121))) (.fork (.fork (leaf 623) (leaf 53205321)) (.fork (leaf 141303419363505) (leaf 1064685864255900868649226977326)))))) (.fork (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 4227437) (leaf 461496689413))) (.fork (leaf 42686259806) (.fork (leaf 100617059377319) (leaf 58203051)))) (.fork (.fork (leaf 4334095) (.fork (leaf 891386950410734484999132217384) (leaf 4522423))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 69826975162455) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 68725718556701) (leaf 575))) (.fork (leaf 4530727) (.fork (leaf 52254933) (leaf 140203907735727)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 4292907))) (.fork (.fork (leaf 137997233119323) (leaf 4243795)) (.fork (leaf 1049843277800734667185862017064) (leaf 4276565))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 70926889607261) (leaf 688339998553290462583100424198))) (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 112713566101581))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 45636067449))) (.fork (leaf 69823216672815) (.fork (leaf 443643552467) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 123709890896077)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 52232104501263) (leaf 4588017))) (.fork (leaf 57613155) (.fork (leaf 53332555767837) (leaf 136904298930329)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 129207986053219)) (.fork (leaf 448207512287) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 408071512821) (.fork (leaf 72020360519683) (leaf 4588027))) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 70927023825015) (leaf 52212482138)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 437334549187) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4227417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (leaf 138004481728715) (.fork (leaf 105015642808479) (leaf 124801482776611)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 58399683) (leaf 11545476112387))) (.fork (.fork (leaf 85214097530891) (leaf 132506789388457)) (.fork (leaf 655) (leaf 53959077))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 473577759523) (leaf 861672762837928402911926845516))) (.fork (leaf 583) (.fork (leaf 52615425) (leaf 1223161534422098876556561989742)))) (.fork (.fork (leaf 56908557) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4473315))) (.fork (leaf 4325725) (.fork (leaf 593) (leaf 138003407855771)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 419078710031))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 101716973658265) (leaf 665))))) (.fork (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))) (.fork (leaf 69827243729007) (.fork (leaf 414380516099) (leaf 52883652708)))) (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 123710025162959))) (.fork (.fork (leaf 437603017411) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 69826572574767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 56531679) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 4227449) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 51138609226)) (.fork (leaf 4424165) (leaf 55401045))))) (.fork (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 434515632827))) (.fork (leaf 114912724033613) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005)))) (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 58186665) (.fork (leaf 4301323) (leaf 141304358985975))) (.fork (leaf 54494462076) (.fork (leaf 668530540958600925356459376646) (leaf 645)))) (.fork (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 57645927))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 4497955) (leaf 4587977))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 464718308107) (leaf 129208120270947))) (.fork (leaf 54876693) (.fork (leaf 4210987) (leaf 137997233119347)))) (.fork (.fork (leaf 48934106603603) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 52822711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 67627146567723))) (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 138001394393243)))) (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 49239909))) (.fork (.fork (leaf 58006419) (leaf 4440573)) (.fork (leaf 61026049810447) (leaf 4587989))))) (.fork (.fork (.fork (leaf 639) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (leaf 48699171) (.fork (leaf 4530727) (leaf 4456961)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 448073278175)))))) (.fork (.fork (.fork (.fork (leaf 58384685) (.fork (leaf 4522491) (leaf 4309351))) (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 436126442177)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 822024830477183337389646970892) (leaf 123709622509769))) (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 461765157637))))) (.fork (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 114912858317001))) (.fork (.fork (leaf 58383297) (leaf 96214716899343)) (.fork (leaf 70927023743073) (leaf 85214231765019)))) (.fork (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 4210959) (leaf 101717107974313)) (.fork (leaf 653) (leaf 53942691)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 4596271) (leaf 52435179))) (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 48588161060)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384743) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4325755))) (.fork (leaf 411158897403) (.fork (leaf 4596271) (leaf 4555235)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 123709890928845))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 15935627749403353115)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (leaf 54122937) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (leaf 4473301) (.fork (leaf 414514750211) (leaf 118211393167559))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 123710025162911) (leaf 53582199))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 1267728283084220674327277207680))) (.fork (leaf 51894441) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 46440415236) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 58384669) (leaf 4407803))) (.fork (leaf 4309293) (.fork (leaf 4211047) (leaf 51541311568)))) (.fork (.fork (leaf 55433817) (.fork (leaf 24740957888517) (leaf 48317141))) (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 56351433) (leaf 5218911))))) (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 54335955) (leaf 49436541))) (.fork (leaf 476799378221) (.fork (leaf 70927023808625) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 69826975162423))) (.fork (.fork (leaf 400554402529) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (leaf 55024167) (.fork (leaf 4309291) (leaf 4276563)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 50735906884) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (leaf 26941189365777) (.fork (leaf 4456919) (leaf 62129722466349)))) (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 681))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 55777923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43085619283) (.fork (leaf 53746059) (leaf 4424141))) (.fork (leaf 99513654485043) (.fork (leaf 4440451) (leaf 52074687)))) (.fork (.fork (leaf 4473289) (.fork (leaf 16223910910703919227) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 137997098901611) (leaf 58384695))))) (.fork (.fork (.fork (leaf 103915459813421) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (leaf 66528037642343) (.fork (leaf 53401953) (leaf 66528306044981)))) (.fork (.fork (leaf 48502539) (.fork (leaf 16512158879041675419) (leaf 56498907))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))))) (.fork (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 70926889590897))) (.fork (leaf 4227433) (.fork (leaf 136904835899593) (leaf 55990941)))) (.fork (.fork (leaf 44025258081) (.fork (leaf 442032743119) (leaf 49076049))) (.fork (.fork (leaf 4260175) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 470624609051) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 463107498759)) (.fork (leaf 124802288082979) (leaf 4456929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (leaf 4243757) (.fork (leaf 4260119) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 24740957921293))) (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 767577834835439091427274178582) (leaf 53188935))))) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 851768033450251791294456725528))) (.fork (leaf 51517563) (.fork (leaf 901291679798411096616602468428) (leaf 16512123694669062235)))) (.fork (.fork (leaf 56335047) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 4325719) (leaf 96210421866511)))))) (.fork (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 416125559561) (leaf 54628696190))) (.fork (leaf 132506789404873) (.fork (leaf 55810695) (leaf 43354087511)))) (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 4538829))) (.fork (.fork (leaf 400420168417) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682))) (.fork (leaf 4407707) (.fork (leaf 133606166782051) (leaf 54893079)))) (.fork (.fork (leaf 4243755) (.fork (leaf 137997233119339) (leaf 4211027))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 140204578791547)) (.fork (leaf 4473299) (leaf 688339999733882083300511727622))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 65428391780451) (leaf 50467438656))) (.fork (leaf 128108474425541) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 4972590) (.fork (leaf 432904823479) (leaf 130305886871629))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 112706183602245)) (.fork (leaf 467671458581) (leaf 51337317))))) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))) (.fork (leaf 138001528610971) (.fork (leaf 54155709) (leaf 727958915513773156287776047110)))) (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 49256295) (leaf 475188568873))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)))) (.fork (.fork (leaf 4555249) (.fork (leaf 123709622395033) (leaf 4407683))) (.fork (.fork (leaf 4424137) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 54712833))))) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 72019286777859))) (.fork (leaf 4555259) (.fork (leaf 52078248024) (leaf 42280214599)))) (.fork (.fork (leaf 4260151) (.fork (leaf 53385567) (leaf 67627683438643))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (leaf 7147429601283) (.fork (leaf 85214097530899) (leaf 132506789388489)))) (.fork (.fork (leaf 55974555) (.fork (leaf 4260111) (leaf 43891023967))) (.fork (.fork (leaf 441898509007) (leaf 49059663)) (.fork (leaf 57809787) (leaf 39058595863))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 881482221023039860632889884708) (leaf 48722395174))) (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 409682322167)))) (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 139105067032699) (leaf 411293131515)) (.fork (leaf 124807791796355) (leaf 50064736314)))))) (.fork (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 52642485) (leaf 911196409186092210183895384112))) (.fork (leaf 57072417) (.fork (leaf 1163730740281207899548793618518) (leaf 136904835670185)))) (.fork (.fork (leaf 56154801) (.fork (leaf 44531361898505) (leaf 45099130993))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 57990033)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (leaf 127008828350631) (.fork (leaf 55630449) (leaf 66524279136309)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (.fork (leaf 123705863954585) (leaf 119311307448473)) (.fork (leaf 4243741) (leaf 4211019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008827564131) (.fork (leaf 46574649350) (leaf 4538849))) (.fork (leaf 447939044063) (.fork (leaf 123709085556937) (leaf 4440571)))) (.fork (.fork (leaf 412903940865) (.fork (leaf 4260199) (leaf 51675545682))) (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 767577834835439091427274276902) (leaf 53221707))))) (.fork (.fork (.fork (leaf 130306155323469) (.fork (leaf 67627817787491) (leaf 141304224686305))) (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)))) (.fork (.fork (leaf 404984128237) (.fork (leaf 1242968575382764907675556167798) (leaf 58219437))) (.fork (.fork (leaf 50960439) (leaf 649)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4407755) (leaf 112706183602251))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 133606435217507)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 138005018534011) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 50870140998))))) (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 53025075) (leaf 4260209))) (.fork (leaf 112707257475149) (.fork (leaf 141304358904033) (leaf 62125695688749)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 4260135) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 4260223) (leaf 643))) (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 57629541)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 29139004465157)) (.fork (leaf 47380054034) (leaf 125909316690019))))) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737))) (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 72020360585219)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 70927023824991) (leaf 52480950366))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))))) (.fork (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 423642669853) (leaf 1129071441495734758279226654792))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 56515293)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 123709085573321))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 85218258296859) (leaf 101715631349911))))) (.fork (.fork (.fork (leaf 657) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 4227381)) (.fork (leaf 138003542139035) (leaf 112705378295877)))) (.fork (.fork (leaf 56924943) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,120129755602808163110930,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,7965368879938467618546880552,8151543455024211180292771898,15575365796859965,14183886583664702,293691324573691975853414862607587234384451833942,127596536662731886683,7824188272165554867971133540,7850784640197076709814669413,14383355602767979,127596536630518583411,116292382422731106390132,8451416384296620163979120759,8448998237509485726276882554,2520761214370643857659362973193361171407852240965775,8451416384296690532723298449,559878120757257931113495510918467761,35851022341493411824233292908132866730332343,126803903128046244042,284473939940964259350765551810427064531,122368679916897112276,8151540208397254207411687637,8313575523995982860399546586,3347527697054273456135469600988,3822993396831870252159535780061,36775956702,38386766047,40534511840,43219194081,44830003426,49125495011,51273240804,53420986597,54494859494,55568732391,56105668840,56642605289,57179541738,57716478187,58253414636,59327287533,59864223982,60401160431,62548906224,64696652017,66844397810,68992143603,170744811764,65205646988452064053429968933109,1895449268470,1901354979575,1907260625144,122296415765287768316,1363649007937712887266588346776527112797759328612246064916959505,69233787912823995730329813979428,127989809984170758438,70363060031578063471875343061296,15624128417435953,15575371702440242,1038482444534174224814389,8507328170868614942659023184,8451416384314775299976958289,303476245283290184458277206,35966588746435723092744390367478675448893785,14334971185566042,1761687081309,65232436786385990002377797505378,166412478611714281266924523848712408965774484396119318172029,146312696190,170726461824,145238757761,146312434050,307069923255141355973199612824554770820,65232467945002783868287072440713,64115557366208791591405985304971,281811021314179117142555161706762604940,329669071140211767414142190870798504335,144700641680,133426352529,37971087502987729356439623719227797,121467850038112489878,118260847290719539608,121467608145554379166,117432083801528930733,2463393257448241758764003238327989992810406324834747,1546346762942753162776418475827936876466622,64908623165520406446452809338982847,4377205961516552059888713082933560316352,244597424051107799771622916636940865998,4586566354429101257452281882572462297569,252573684006177816238196290913606439394,8153984033592630577723019749,125910553063,63878578895476778484060454490601,148461097450,146850484715,145775432172,38052098294322123421338956091101677,307071221468006483743830806593305776622,150606221807,967166779398174318821544437,2406655245775327924966351572443017963400054070940159]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 96489106624103388058421703069696809289578778710779709261061964261822329496143102842420813535014232154474735469185911256928874261365374501133288458239806989138515834663810065115565916028691784364136520806184513201196370292077173936076400798263824484031315260495783929790546781243373582055211387846635077081021070416861391371674665387049727551976842886000656720627692055128801013741043709951631624160668219957762821006564325538345548601674206448942250885532679402332447183338134920951715745188771573064764681508811908564078572027174874832819509444336489400108128999912987770241720291166089749402407497822574596799589296574177112317423651530825953385030524851715340920469951254738889746044936438886352718799007759811006938689250303217944562799595088633006431586933961104552783729091232839498378002407692798309570373278724332783532801629844497971179661915014451944194209174778707323265469756116321754015039558118006714440108602655678491794373188141356549980251165581083171868987921962361071623576522424039950911373089644417835537146795133217610982357588895051946604968480761478910441877750872632979134312783304516005334890992301866676911756933940377684029493586350299971915038393141059852951562066373509118523459233738554564259933852458264004620165726980243165994322469524430628067441655931991177612029763458402153159392662308107372187243213561533833832442303299750049018273618810749372083206728668704203214637518013812024963331513320636213109861898681600102203485691747296988509889033091567794965068614787916416583344891083901192977318357917506802341820872680151227021841228872751322979902151286776310842593330049725360848781863924793494209015394717299680202207407907949420489138813873984298964261151710807804851469875610847859951236614201557605289642236350294269209518391087090992070538944161303381261774830592667202624773647894202811604123989922420032761850689794044756394415165771865483297726176041299564724790155730740803168117569292452420752479657274685184393164758703972819852311476788441105374195637605870817135219188111260938260890662192996333721428030791768144501829929970510227111364227252900916823830967474045774381216345659611408080523250366861279277480601326479928764327889771673439832563070502445949674198498000245960962428651712045477401224924674024827882278711699307888321095867308140896447592115898641944934465951602317943780013988280241896605473469613940506219179296914348068474326179534077092203335409644536549581994586796901380550290865569740536466768916768957181093127857638968843319919762710844339669606349519874031115497874840414155725101680446407069729611191370163754077431677790031919092370370633531237017932529083608432850908957771022857996685455075243450534791308715641000478809000523730977511572214349585320920752001844198230897450554217353266146460986374463869532149684888714495740814552265835114127191167514544549292072300511288741001219110625336184237018211201946832048058243957232723764290275239777971231493179997396732163182895921876374314578899417476639221665346517576225735167162586100003584468391495847827323794703143974462803883359890984401182762428195335483607844199553686961301368520565552705142003661865299824717658725137338903606986694)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20317811505567605945190696984036569070893031815450300945,959924146214113622600290835,36206147532748063771022606091110640269758997,36445706319060404449300821814742605090624023,36565485712216574788439929676558587501056536,7356828727185507732824659269435200897831558848760349331994,1906829233628789268760224428599329563179497323753771550,3644632100508856551023087981087,20174131254309489109441752235308088125890412890625774124,69471743202997441995268015886895,89162127092199144606650601701643293897115918668338,166443439833707032866224140924596245444483104078324285149751,15324652449206843,15271869448294972,1797660381759,1803565961792,15320253865824833,309730488805485317272237347229064041043,20924676680011631832902557127866735406971905080929620578,1031704150026294503215717,69236481321630906087779769586280,1798198039146,1804105060971,14832005203464812,14831999297884781,311057201673539447808240220712296157809,4165452682162000391079584052808380983264913210851578493246908952789893982704527615080022394684572784958476972,148997968562,126769088193474859700,133427401397,37078631791630172449036386361152182,1846523040439,1852427899577,121503641340619854522,1834710438587,15078319967539901,15126698479162046,306806014093868873628156406454910215135405183681,168668389900967863533668204095521408405135891104058608095968,15478992077165283,1028742545615871454319334,1022249291701925692150504,508478110615478563862987335078934153446645817511486409021013699436622495540344586908019335341949631697665,1394988688891963059950964759065707037722298311378432697961190158,15554643122647213698515591303314993146076180564737641595451512822047482717775818273301445530669665950470945,15223485031093026,903491480901466350785063431140413410432439760166409413345539789608,1818605889776042246361469268068533727859497,765278711061918277143665614053573488330537675490883002453918315061387080814697306474781913249919731648190848803154881975117715007251150161417066,62394450202196349989278771958789270828849398167988665735807187489881723228394783043405384434716180398847694300991765879034732,25151980588367353846827924534793069,1381731450068735314825150691765590010883834043187125076378260347,6222765243669136374183977494476395033804160993260540500175920738985978078335881,1395032113757450245243755493335406415737718273478858999198126988,303082239347012352869539428751481508749,11391559657280543791900538749474444963954799334988496865152271553430,14682447462110105,90937089852088271714388882520258857779482170692646168242543430249583524,39025891684520515013292450950026150,93349228405067553192398705231561427944952463548869814597770494520333246,221991379978436481854760193775177634757,15239513788323355434148577525194990020974654054454537141938418759561872895822726960088,1020446651690516121269331219770987651029423530162855272496287415062723751305781103376710721712547697783342559302645,44055691537003017866827342471762935,229579515913180693327165012771174673760997644268550810124151726223919787086780949756850565705012223]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 54110637979232394056881426194769017931788627406931027209014833546861546321022639706282223768518113879409026728071487239459020166775027795563783923812077765991701998128128365474970406742134474431368836500477685483888723525516509933196990791854498299910024385273367581990426311539585621191500420788052028970935187621352160009332223580370261696390373227341939220367875888347945941817499604279550913789645798096583080091971716269426594634685400114878544570588433622064167567418605949730181188692817621555621937354124807425001552951801049371659813798263618366082132476107712757406380074175565767564190110599375162700173954344763341366441837469005365045816210455676412780204529772730577408572870326723819454893122577951334586522896931322166891430352012728561634068548306798625368349652707026963360153157044178283042190591177236215491582126331726334127510140768656771234024223418489261172221693775896598513396474568775224286870694903220945235394260347888568311538580022396132738163202173818947057029276191277448702452342007253112016135517590229185218201888970642606733140900664403831246750996354392729834361810887446987091640926326152288403335881170436777469713754872865404791211981667751252714376671570341258616299796611491525194144231635560942225236877054018941368842825916373447989416990553202780463438105035900649127734380228957512055953280477227249174380412117545214984640935579922599876926131517036027003924754414053037646763681553600375757504457007040057606532191371235969754094128789836084177780683623243776084986398116794037555750903922417286256227814250668163496949135380189208920222645172643352313727265766942083572282714589413978291441530430088626491204414000962515804000091255878009687960670205050201158766958992015867371827072864802073357198549181551028076691540917697343755486894271389479178035198590939461823774788611367287466413139095865431092485116596909029664265960070264088114356987184270413724363212250506337886376854261519218173313069655917073701034988566255403343508863185165005011609261682203546942756081386822146984907295336051952277073983488219544300539144802806011651106435080712767279328538742783378094142658058983400723541957752503089617596684509817387408734208102212584282179272499470655963031549289830214339078291102873074635507006954035112451706878486246478988622318210219109142723559466735847173859751730849459794689516587982738576655781323512923335135694586147905502794207497452444425882691146891719419586195276196105773229417537195744670066373385969262930305061273869768890877876231092377691307013241160365794743657676384773501060859548400886180172658038709970492166945571171452468950648115049496448927174708193437823352005720048144297009420488600437496641362011499148287581274209952515520586427781623445075246537991259895196032635848216883320044330078582589352331653396463471517285632530377815481013034257946891375687053052439734101806565783014693979293012)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3421001371233980951501569065901379944624677319636461307957335349042877640740041032443008013,8451718616184010128357430287,134473048839004391865198345694923741438059707110418,3446508917973028628182291422529755455016764599134460309082114410981698330476800785611221234342726556738772874379296561597850477360993526201717283083888560805284,369151635429873590075077878010222957048587408489025533196822285486728411330744429745585,249914984625687904230979151188438193586,15205840046562494653004327479772394465616534511364046783253397170210412698107627453525514287836673649317301,126212673542745928535640660965724486342263713774558280813266636566470855782324579396631316144460032301621253581,281811021314183953288591506789509633486,93547390294870794842073838645457079940758870955474,337644682622688423273093138116352284115,38522523073886695181044569658838647929754563328846097917415782717231469964626250528845639508811617228826282064662721041434068620088808,410635624274512356163182456684632584656097220677034061904762403273893446983070680978927,121467801659600868848,1610410396110087154636547836663911734400338752238458355,1101603216089123978159704847960623535298879574400046582,757024099358192247639132604437446809519000308685437454733993743864,68228196287079556390831621171687763090495812111262061549378556371743145629155750810251084025364749767531994759866460771839]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 349076134633340452712567730808526843061149835063775137683261816231900259777763328526267776191054813978172370013326207516074809088406612143759797161433919336505345227493568649275745713644922853603932360189081817792333327851798732850100664335264091030617759610807635018172534069962358410114223799347841351926216977032229432606263004289267606154306558975654747435291816604994996310478113787667909614684952747172983968751422595006641046902160247795310091664348304760219920004909205588810271895016928196943421380140299593096093516692803967375688249077830917761428287065001953247552646174289362293134481265618032325887275598490514840817712130405398095527712942080594776967967810758123812204922350375213273446979262387914601180591848989518012995380980108734230529154119617845873369478593537294207428394830909034718127932177073696420954933065685346932630182830357202596178968054467857054098649302621403636022510291009964972054263254589549860455507346725300656352878798580504789041434709009078771082959318331126402549237977280354867334640433891176846709322973184967248387220835736700274763402794500632863849555680075994282049336939661578516017107721770369423644418386415099623901042010814622517033795325553772671227508015955060121824946786322829671350796986104319559726413816489365743184152799124587560761086695786571911554372880358854148408284284804588418231839559593832286444381680175571558054935384019425981626868256849086921867315616976949916132680505383935350392418873359335914834723157158051542275433923755258164144521032266443311983620459167827044810075334954241426525896261223684017624514118143911664736870817029691706784009920950325941753135743121210869732268851186669370808105029085889856594460122424486361854928312397276626202417361336844524755471191476702518536474782078454495246446154056847554251271103774088659832982988341482732003962004082131294297070898521151708484975556520609287951411509897436884913890627488685576382363283797137418006057812588766031074981199125463385088088806975398037648228085085628028156114216331105894839817572069318739278581045512501163673754306023099840893289633348466011292311343408426075557647252094743581075896202716721010517951774795030710852669469897651983848933415994573074284088157378508735559532072472043176892914560360127383710541136379648391626875994305437968049896535490739045297386575886342364105263912160893609066196605955244642123885440120547534086412392467312843897610484926170090851527401576285507781818318395677751850144336633674082915691878434459928279213708572810581425502652982192569395320277070193300070908366090608979021467677718682995138206570200651142779047531810127988672642369504078987952691725100658294369906923673703289195250679006438983490013305427746014037743240508)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1363649007937712887266588346776527112797758590706408139759130425,15474204284393277,15421421283809086,170286705186276235618771006883377395572172147538460761823051,2538200396985001069803638504954902129411410178086739,15623744308811606,125940452402005907288,148459788121,21312118634539479954558241185247429517681929862465228514572852506240922234353240245752687656170402017053738336662467666099882732646277608885196666,14880365998348157,15255528269179729263531745190806503339837822860,145776220045,15203593740067942846357643570325945577058204289874659588500259684796188512224475566768334162244913663678351,721436678945659073170893001800667029246266930610050962,126212673692029695732266477506987117447250238323258524855098083119120869602571348952070634128043163321810392981,28233801056035050522069333566802968463277350418752585886027821761064409299482436406560625107778908140608965615802602859140586743663529718996397585146498788530165699,115589905967310439440424001337384536932196507888826200232818166746085364412658902671985552798758075628901683814583894586184383531641241793717368857456047654609753801573939619919161618578019045977058547676,124547839918636587797362313572785594704101712359447019000553734984005714109870931317966331424970749817057810400,1388953989093125648139601461250189465764847643522337860475795781606839581199627136010957042698596373040282199205283463677135022966720012355863263195273215]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 716592357141746165435276176520424249799069299864731764365217449938251160540539852962935535523014081394561851378905109039679174703637245764011688341592904269181596558866703748103394211282727112607532085314976116684779832989819344196084962141809729466865665944939631507089354120407901605538060674969981848587453370061835411766579539360494853924108249655238196534881862690365094913056058924950586371218513469478134764890409664750842639070290259220993243086433610103115961095812091617695523240714585053360386115856854707820548413919825925436184063828496300238830995494934939570165466136440358410761433189843595559565548208396018205028541427864176567568154174819126739867043056874793744655876125870592338534701344568742170035467638481826513644569601005249919880823745812241161118401379491804018090174480988009846665982374642960315414136060847947906704761895112275624642971901093871386066809011435752824051809411872069116513778299432030637779477278056222631985097720132882645123733818528929992323971374882878128879227955266222537006463345240744811263684965696646484125632059639295285684824544909525342037339864640252786441433119611693332343685080351112942085858792032363521599933751632750008064673400421378553469976416821359103496448215407290674078892827062355547536245374491599213351278361966630067347168343232768704986326733275885787670326462315245692272530970846313777182556553726183199522250996284023217360223152465274944627791422801297412871943507906963892595445254279663041623549356751537585868047545262371378551368578545030657787386703562364034624866133116233395214416790948061557332628332531701605283196271601188413495549872249025881272770591905430243266563201189465274092065469561785053999181799081419465427434029295872644996832242547278374306189319569425449123119579098491666663454965989935682128413114040502670933147549588854653544925318214561506069362183575717681202849817214726193263571192299830656188390928152831845303063966183868773544984682328702643525897578513679754690296132837534634631909481738510628517414482679224844226574307687958406299486482843856501511327934292757815240763101519815521859694911733670377642211973713407440726016062992776861669495893389460253163775181133053812231298248307763629576060221838251736168520081284609243356872909770949443758527131963177480664357968010685438376346793523731382203694871891933488191472181288028943802297315876621238750794381988684890447896035418311384166975742091428875232916162422042435791733225933918597458716274086202684345275406202454448808004358263098531418468863082569952542946104098003452213512203353277971334075367489560799373682307150463351171933551523710984331944805202907482251173433188315867970740296758541577082374454452293119999250079040053100588289988457450890660881971786627744545966155149206356804)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15131114779875503,69235813989854400959545846601909,567185007398778506051506683612305590,124547839918637755960089860916027647312713721088127503785239486935111155284025845786551413874407822647799945404,166466546995960232461762439057797041664264232375649334597842,119089606531404503251,64907355517322089671424339678337260,51356984942745475502493732690291087632507936582879897500474950565200516862779171396300913871268826602580923079003728947690463137954036450238655222618471,237122219986549603574788189131265888544271601586628581252036931311694454003744960344251690626226564,126764729727234611589,15814508742990576089702503368545095176169033852481508224869387524552617347297779185873837351972279821015441,38682501290526603175637321275183071092644247,4721985020816235739213540194724495858075,28945583494451855904220554239285261717433529982611764206832472512550178773803475529989736798620,428653131237932566656495672287551201845773574074125338742045911568275762898016707811767,28945583526506070497974004255944797578870678548731483295409379936882452806641177621106792864186,1544543071196068588884867125147094755274978732817127869,221997789259465972898250749747359193535,777065233178085046271644324599695083364378630752971100546504897764742404558,427196129710560897276318282220529316341253787911177047137291405011200440114970485856724,749705797335157475077025876931602237468308938224166094220471105005914692065,88066000847858773580431274631656733483131696585186,3268289863133344097525284805091,360903981682213478545004574746574330340,730416145139295392617681729139864373028979547398478309,1404228584298678028383877575822514100651797315624144356554054140,70581075013579181215741166590463]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1015863509499353700679563925681058770616703106295940574616198776937743291820789837676815346074202688363530031420214707153440252951616445984445688697005450533315852388774546879101768267204694646835287031638249866182543428677787296513547741695103662241773269128126677380344877620582662524620799839529287079158204122003768134158531711999160314935173457532559264945748953460832080099686605154389934804638325886139848070003071117157822627280583210412808527531088513302286268072710706179391545168623190697752550065658999338353650185790135394881221235682371077872001290041579980403480642885417551354458797154428119622404730687721462680570155209954564658094519392697176790152853925908184895637606011015829888404689959449206688436515591858670765446192951083687036045816902066165383483954432464190835512435774666820489827871479410307958339623014174537562074256209305968561725169150643534656591264484730606236271650727202701401986203095946305907065982493980867450767193059512921481634244315723820575556911487880450146688116185928879098451164684719625710344718241430014035117588673940770459325543139308254764897934650512374390025936619067470949728170089472053492662789080323983053989246789003859352975955551587360813005031508529406909305444873643116432115111008003875909471832120346259045667213858216567251478917264625875501788478397955830522735802459985173711207091307376331172643865419159988546618351162380836401706794666543912729518791598856662267052660091192653413516270354448258510781889636461651398109272284582881832507224220027394444422273067289878463190746548053593897969613816369278410034278343400375212383302762365728920029723444529256446788148101247735736980044708985359424505624851526457284050893823033471009787265871613097233011084463605554575687820875388804521537011192468939962547526521687266299604215193488701242629852720294419717231930727585151447404209804131603658862273070931281250706735254021280233048918992809844519368851132606723655722519124491330606810171008493018764710782925435786611515418176781488875127835481496130378035967658900051804860445128467290145340106802494573647535794650805668773594575952680342367550258659005063923625355935175419636702541343432740156997108692192754341609167851347013312094981574445691360639299857666135171074289885393678624410043372058774722292761276019181410059372851376437477001645356547158025958286836818796028962401859790529846287446576824006683933698054401849618584134751168655962789682635510725389525826282555062597176454343402151505136211685485183997315024608841391986769721032680766492130960700054704598679367181962105311422042822061692685588802711362844212386425057093825499311931622782032247060350223981775399579494154138073444619885183116134857067782076473493122592069070240352167449374291747448004227233187368482)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [70581075010332554258768285506048,57004139461467950948881932758473788029012697029212,1020447092042246563440612448773976588470355036506754761494843938841608562205027056710356899555755646884418311789167,124710837602596231792,1051739546661867618933364,567179788214572678761046820105853564,147386047101,3693336544184605363,37808897559263344393583660550429411,1381733068419945430461196097402779358891710642227574595229752044,124300597997,3533396426575448058834717316399511423201987127530698644459152824326471289873190627576126264,8748265812563493147306099052344112806020537324024443425228990277648542972274762073500921724748063710840351939552451421,587086180760775114447575832849596537248542082326317159831948813016576778879502318524198563901355638546427106230926846684404614,122688936840,225985959985051634747715398348646783882,3446508917973028628182291422529755455016764585589870335634556400013568355094563253180893688590531696535689430077931382135076641401596913588477477528098379504639]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 28919839537640881042687236428342559457600296589692193972935893402687686135907765839595148343907831312623024510488406264116444968810418829377564920414019818149134927359096299540575748299372786496182357010783646587262254252759731604431552223134134982411996791651814565601014893888966491402260368884903058171453594510353121637904133881777809418728474703377003871468870220226778839963380205713292610300579564198483382195578215698958717949342375389116798982019703641246924528214643770601981664170189015816796713606946192207376257295147269694122002259815722079036409052901020944079830604975144359869015271546692821402415886333211422960011082220642976631016329067463508880005431059655654190753026585557195784356200835540080020042465302196095666642792720285325355732108727079106767239498009724571258771451318472731449248690722485939864693578470053356443341470885171467541777884148079570009308083713502278524770460162756641696862400897985047899667200872219016427114418062954355094875789052933040025908296333031855484549671973383747409519956526824392462008927022830495001920043545847402561616550404641908460830032716759988181427829184906033407487689080773671547440194308486191089925522957608116895582452357135035116002280491885593366111601654498591689668012165856751964333716327949969960948793076555389074972383614017639954396589458749315702764769950132943524774101168894290643079749765472285978441427456077130262209745267182159258582567845715281116785746288456241693165724066365499808301174068036191442125105012025582798416907628524779576924053235484894711220803163922232201032883048179253803365244442318974475466446539814294350247336677782988178604923764471324974550645137801944683482610898160387990910472951029796381590178664468624232834658453371495061060360998312734235862381656825669875504686184548057110079566582153419671277666032952821419301192238715568307484139725750934717314855809275959295689396829253468987978739201590930840575878089092394758162442238677037641887512507389179653493722404977503766171345553805370520440588885794656312101399210599960552856176312851561228414741730676621317628317842922471018144520992591482243808101950444228033243406663127089765027557702425721457072926479481985614337014293775304989463290029327674274363616815644238428817928342563072894003562262786810462159826355376519721125665438394560268142306183863098059643249018021136428640705206602100742811900698846124870215423866643896922359807852444171705944652781750736041441023100134819327862882600720670942924681154665303825053623336230936401178219811351370852428065138117979559613007641851648423615131239992902801658506944405340446492046203049011488496708698840073247139595332238968876727227431075155120125690362690783168791205544438543606078080170591033)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3307929333751311697785712352259,1051739511868956834995205,316886800124171880107262979410813954474671971420,21332293111556207734601726883917981499227096578043288669,6269163201018734802550504478795298783265128977402331237850946113916078718600973070837513900301370434885366570451582852839011852044621925813047106746,2394658755651790345576782378744409626555558394831838397,126332331384838102276,94236184977733524398550482031934752163842241467446130019251795927932165,417602706449460565341880642237610354806320416483746648691755179511598654055356173032714,1899307026466472790273795430630196684150964098796166840756211096817429933421331374568967823532056288547,15175076990786852,995358191357626127555877,15570967213481255,576414167304315092601760240004046127,69749091081586327639149313171943438873177808580180013026895988668539148162495117507362973956225431197072970355601232932686976996909117940483165409367605199180381313128503396311084122253420929983301929963549203866,52766250013831578420071106837922244509053527261924982875080217547666479804399239244232329448625060338960343857116274019479844902588110143759681987354987281863133974746996166,68481041500727396103656829676827555637592952576826166712032991584477319348156754785259146262460418097401920337467768413643,2601956291546913390426725128945034432297274142028161198760240453777639894634486354957328979342603870370769153478566850178351895662194815835647]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5487300633316273005241164963561482355722291915083954656925394347539187333234040992760016882742191817809422895368745007948215728757460624439421091775107695452739615176170240700431769226144056747126019835764676815515339354101741522180596880900091617110303111893665654561316958246520820968055143871658855363745215731900632594732652447266094617137193806895628302632068519714008481818206512996853090354459020746466805625571596633722058134469865277216573461280693539236298298429357731982857534545029561028630056723444810489790373702222881493628531984022463378038117154618906071858625308175342023063391357217886734932195488415939361410253248142753225150274232461303016238727149824661561004613226496096635120633628053222412947262434374348288645576296375677196718182325090268056694443274844359627753988131084545635250402652385526268578825731509031852847370700731781733562395840819906518675922897743753594008136894764608032108649422064653269727255338014393407586611540422270582935365239561066288588553243560109441511909868905829850199338618892713064815622168797788021954802398461558690948248641184207306252052159861565961248685478773289555096269569242375716837108999970873791547445891103051152159960769558579215653505131001005583586055218511056948176413276059263438400184106889195071974384133809609880455661580644429231330675871297008693762848792637580960818809896139485855938553661505166966842752401768786545868798333643798992287025718622680853364083450904952948363095476147822779907123724005413740243883675001926408505377970378354596214725732906740710558766242030396804915356924665542436014348446245426507409726509604226102375602040434672574898387511133336716073934032664806169182038149162116569778143417030292367660996147898828919069186917797250480041535568152837984789800848686359015930909634361664203887188139958145322839183706660107650946032551718964343640752241875814801768840976131894881725967197124045737362053198673557169455009852303855050687311852353336347984875054717967431947752957493391962199279283004107889681510282321906037042598287876956077786791164994474138939269894379573053058539400900874919002019038499029105286087630313759158599580136991401494359324102172712054055846823395111857931426467566527090646899905155394907044220640802702565329194689995028178720455492579419007959955232513189328583570832245453994840224705130883943264281039124955530881936299350487662076682176597556497584996602068120575914773212798791855606051258054115138660168179178560142190615497481017538771539211013802609797017929542062400468948652029909955988629341530888566903086197552723607873212559830033614223334571880579432334654435167655463770292460021085750509480241059586507435702746046823673357564716881548556900980629868212045151841545074301259695163176268518513943347003331223944134476599533240876)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93210643345674069714495462708548071380708030625632380118819825076526028586807869412387920029718746621447789656958929559502290019400615705275127998820235819982465,48414795971975897908767721676257258504151007478133671081549450,5070913132336882697309108838115,17228848493038744660099527828258672720603938039553456474163299961731653361,73925354284331321943031863843385647402259733153454100823154429,233324708260243780708925667834207359555061147143096259225818027926823174543068196246895934192492303,15406820518178808201978067375400642959496824428157037554436676233132849117915766831303598512024591659114275,28481961863145030005680480931360909627633084136265800210081113760039819445203823491540258922280,20589403073717081877777411223395738534752574366012841772,1041998045708973755408174,8536047980341835442569944879,69927305056879083593766737878833,28024843266113508834734937116892590818361564814961791758066319459689021537232126470377724092246,15406820519046593676041070870128690007182074139271907788388914088587359003183017875760774216219682514935651,113045989613383809703780,2103130919560810474046959693700367019026398186913360291913593149038445,3541083092314895961376751822329660093106656922973355887892824874233191434095772212172671148149892446450888457701632659724734530109083464790514269416254207057243227955429685422301138,95995243620499696110583355171369667160165165693565985437623925255746124245884691359155058599518185335870953271296907887767508019207173877773603839881462090899425,4656425778339022518417799567762205800611958096515490828361709375008115237642440209347528973120920992637590829710218210324508221439]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2944448816630211620235274623975951035331779037457458047913006253914837819901754458140100056608482765755043195305361853615461792351601260365536830243037319209084877895018401550126703896845978604569200783201056910595506381182913156048062863214403668225087396825238773035075352664278923304573315386262738829693916812656116690542116135786061218370442897500240965844397925314722401238078478591363188473357947673362330848788952458512001705476722264847982283976044629482498137136062945689378508966643296281179599146171115351147082824728267868161962060785740387942213792118439477571640127514600633864944596130084969675932996529175286147964546655862210529386192226643972525440954116067728409774459226081617389546821332375984038201277295680623120112897558781115081815754007439748565843869726745812682894890592344702312688129906530773611996944825996331810761250761165377310412979200793737732301033223274728891012106341512080365660349674698517540558317652913556997599723070381189396553081869323168358171171485398485714624892106398828269395880994863521369821119043885948324864929739312292299947386641855822111671301098951861245262737801743050238159454544459887976045311572258838407103221332288633056644358018712297362993699015149934540952880250477959728249851942000316356808165957382359407026974131202226091273280313110227419189254642152262167158475561762998151803530607096871058524200254061514338731960326142300797394968322181245203984701081668815076259488319670114727967983373996220947992795487672856303830783154305851562878780254925587942430320324669531744786637306286536008372397807650284604991482905361455814702569275670099939410357071742385964171185517535388614980132969360980321843963034263240596596841927777437947225775746664180840634123551626868750958938083317816690274683187924900138872527865554436217481302859323081750583950268935901779380862077254455920825670437996374348426972255525978137063576902105297933269206497676271209960601309657366866580186857165154346450623076750414612598179847341550281156112984338801689170227569593505587094469606395468447462931071725508803123059746595728456512045662331471171214057794579387930134459832888066240920477576278766613819310076686770662004762205740586340209631257684655131067099410262785225043440720018504315751233545408765063459639136354975179485061782137282557920062491019362828204219878242595987286723084107866839428269892206974393718209668783537635361796713419711012661950290064700294471035586721670083862074166569312444244602599202070712621009796099236759156723811273250968631645273387014742065519609869665553598060112039543933322271666425084735119703789176003686690256143005856089806621088923108590289806947708020318193114574172035296532665771870753889585336167529558616304215855817064382373941331046767024144925)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [156517474458303209121830243986759581312872513083220066260217737759836896076080,169549172543473231928073010710405205126337013666543130623742868368382134164676948494693268572692645628018354947591330498427376267125849439014326739353,166441931260024520702115997383968638224296650728397904912797,166412478611714281266924523848712408965774358249149995000222,20180121949520908480503469139437392169987982558119436718,1050768539249953349095526449530696432409552544582407679209260857189231542722968964480725858957944490179374430134703,2462637217579070673532466121834607141672351533474240,148458742209,70515884152764302493373447363020030877505021442604647617015917000616301035215583836650095413628072026347197586526546534854,1860304875248532084879547769528458061114861951637310686892818475904551438724637144,69927305056287634861903425380826,8358259240815172450480753176892897000727083801827866183358599458085708394886871700675899683858296465814678444462678498,2471431516453561724814123504907929549418513953825251,166443475935720478214188026392018983202106255619169961746931,8695319225090647137941802111149077820413361697118274852188694046825785677568845567467706885374996837112322664161190399]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 110585271186676869963925815443764313366725506248511509004769437351217839884540697396564912299858483514254241674805201976853230888707915487588713031258090277832288820944157939694580284041193445403263785069002861493897034233541604731558780392797217767288237718271446197160348128152812544424253467808635901111663846332254335049207128232825670995247110059752598349716270041495679764918434033262241880060260609660109238801049525818965206794292821031109681192188972672176951118139443948982233850751529600717424016851133030524122785202108793235388356533428532810280748079712162992239357775802176266926002640050574362918338494309845387975558901039647692208930861242619481507254947755602014320534835399415323199992371225401954368715373739136535386140919547360342622648564432215660926415736112622029465459980779569070874661251999492691380303413277855852569355754057798731027156467831070790728606999880051158966016397115543850233004478696240465838496424969983766921168630747509594902991727119941476564923329627626921051375583143176038131290846588556184441449076428090163041935296759785194258604714265509972503791391594704838262137964465007742902065516466365893376890167829752204462251280878080793601948195048830795489388597669104847684227411914953893029080841147342414055651737990610548836060989282680245325808521399676488000233969940376340036083055355879174128588932275557490686911520762456933386744122664686862005555639350208087610741421675898896521810873692449728054843540441068358831776029969790521778680899613329201990978936187929598113349469586173450695317373438391464814022596140518496575955063407318468643354334077413050566285540810685276656274927996750950875198052527263355717652875342079623596838571721825742776312701870920866007549696722695183946557603710887500928497170437765454902495974832861095028864669827611742021958365526819759977587855776191577780811294989180120112610142198854876801830444598648928398154293882690628835792685289210415198889430236046050258695586788025950183637016178318125244086003859866861512045100578232791447993933952912302148275647566597059082394634512475468897401167853163941651727705557738074525929044877517419117237210624148773814834400318906698054256116011308481052248015874697451114709681979079036450970783343356349388581785053198239238538292299436465866440265802461966169439343692582925547481986333847463003456335409896090266960376029634402990375099063942580572340901772620202414531320000402364061697851264434481456242847957694974010134421594306618321384668737582263291645914921924713748526825390029378201884387518970502155820595397409134561696946482199182192965741983315918320019761094881067447404824104628217338088776593717105371128519479699422498022369954683961752600466904230356997550383038591534409)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [730416145005420137376698494945947303714536061382435351,122296565148254544446,1876591485575,572681748346290966598018158214357787,69451935860136988395560926028575,127161046494980154145,1051739115552189626393431,6269163201018734802550504478775120028887794673397582072509048495671590075090772682715678103191668661705301178685532327704601863517734638664246469469,431323961569023170089977037769903275927472477391879910938740056358414361791500006990724,8398524109233535368553407365,8345329897430965788102206342,126372767029025153927,297674348734314108140807616336554097478564160392,299636857867927768857386082856496904557421503369,27585295333006009325259093646648202,439312087620011142747569812008416234774238454512618108676559130552752098372303340817573594273866355363628347263756324031231245476922924309004436162111934245577882984044763915263]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 486329962252778990981875490930246584008245378293439912093568482159126488343624924348043909548226867278485715638402457996967186214638853114015164124049405206178196830772726791267897169950341798664298216246014632272899606076120191661866548053107136488541743727419815809471857327014120125200355026696150484792000239985379933421022571407506784489742400328218070727871137016536613498300375919808333293676718489935242011268760092079883841300514239262917791972628409363218541204999319414980597595603247212169317636516596209742283795983744705707373320558007676697526958295937279230125347019072426151129306043077090279788892595857607658998003708898456806298727720337271925781305380388605185148330694285923713709626567853974225875894271194935009093879528034997040555564902175793049155141848091630891323030989549684898355989459613178952553452766155938136688857772838108806595095603070408002278381994015293191990999881522052203234849406066527746284656558490862758120832563199347195655320084325761763414746380285120269144154225185703202245430298576265974538377490933163363113697917630763412023626974501366942035387805180268928053009862550784947259042891103871137675119493577806858658076408550077108790588190597199854704806557042235001100497516456006117287584381605761274020810810632598129766072504555216247604514960681091866199031515559374580122748686788070567883124345875412993075843730638084856651013963073208364566372482195578082763150599370574899505872902740838086572567974804913819926644630252529261240923306662224795429133923662815649970306192792186951110033646004812225335500756692395179007216139577022330779036407926184176396093491568501564299861249338551491236427034270084317211033883045799005386329476890715461135727679047793312366363764353180079196326993052180215615572363117905432634712881283223299964748051003305590152041413509103271061452204695599817022576207948667877753893335904155332631502578111959408379807416740201178163346490207578198030456982039084097930318225306034712301721128987486348624736691816909251411759559965621314762410292923002875379276807694211466246821804594274625021505726542444965672760576862906296769763598139306698293594248929886107656603799419793920627676071494888554700479090012228588546071648912598474099529666595406678608131235413525132817463632315995862807651967146140662056678191364409262292298481221122000799239464887308423224413377129435391835798107099317009205805548845926394109576349153612139274941538753809803559137511097542921563673138657375056302896740711185477649460042265875258409802054495248300966168985798506556774449154345510362096291951178763963994173481311051199269167056325375160416771969853267223806547582555055381721209665169865805209799194554288504312767057565434064081465198465577067605931509149662546889436807471119180700553501600362118192955825)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [765278711061857275701965878756728519151342123217478280335577208944285897838134719203503108269690385834664525493995729805812032344087459094701089,305740289611161949215212099532488090659,52651709655859675020773603903998645084651370293249940506463055230814729055292007481,38682441475266792854423040603865357403104345,4692738435204877347167925724912043533420,1051738754028333201695862,128386126751916303481,70580990671228353688033663231099,578199019349436439635096395136181380,2652188216454270788032615732403498245140264226566969545888345791072863782014343609398799731041448904032909874803199811203639160104059902207294,317867782465085173397868791913897940439136019783,8451413137669663191098041672,5615722234840699230775587519193878472420836558218959693130,3383850172471559385082265905136680027889744763891815980027825465238874,20186103878532397761162535337291200418741127839771370854,124300731751,11174335218495864964936763749657674968936541382972193515278618240365,102049589901547967529215909923804648058451169308687629941122416,295239745488717767609483980853818479785140356031860,2003742097826665201880670036961599782561153,1886803859477779753957546047814508133087817173535595293130336897094506109910747273530206885528701674903,6222765247767064724042567783907934913034419231077000353872754133313091547080113,40323728169931110508821048235140530,88066090088961162251426258051801054532022204376501,242295450078797490678529686713770572579693138451874042473818871117821765529643293904523293005122680227732523340825373314426201280185995949143832012809552652594539831630087441452163391464959]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 800418659611714323311003800753532363345164159565892247406957551676552435462362508905200116336313736712051219464251605529371757378647589561129826329444331404013358419248150144120588889229922474516711520712694917238235596269402372981097136522222181279658005918569732253719934563959672303547385938529220669162644689161026537449203563633006104563136429288787738137552879348841399459188307866071149238247929062700729232144050500536152332305530450516866775810813414324436178136816627627884499654783881884158056305501497320201081055530205256188602936278177889835348552121791238412877718323900213179740251800535449467639650145455066122886307555477238574730909186578770552048556622705907097814370327179410173945704826576437591554357577924160236926559923110383321258611441586781234348594979062395513253304291880373888719754448536561536341788948683880822425077078508231793730185544375418411901820917057250533560743142554529158369134067521831399326501218915638770031222723216438426826242363700073459530262271888537783794204322560032257916777623655805752885995012682195374550097542455412696642392209077344830872351923540797558594342550567499746694408546180335881421546019474063359784473283635366208158665001145563634885610869417688909493141975631113068412265713234716837597669398525587205015478870376707271311782189130146820500815311908126394972601120915011959614820027039023307406865055329397094002492935584655307864489375678160125873196093286260247514393701324313843606467619510379456082611322199983157048775927442475588007075725451504458019326003258534709788201096450139384375548575674104447070758752959106367314218619844607268784200555234856342226161375379672626814903715804096140461771422991771716426354086983356626553010099245873868288499180640161298678035663622827417355895070913593361602442239353082135027899916387381925374848385349390800774258545470899995963280763098252504407175037642047321342937896809955102290272039994167183294065854818564307888023113660324048229856034474674472311508156738110424720785249788776703665148753553866318487826423244842574024278713494781565193223059676337239571380263603368608221810783077569472635927915785232514488488298482373971478063775578018437596270746032233986463327358794856560524341545361729741472294555658953831540639063022902392247972599227370505929959819996851506582102527807900133342717322445759231854664090067935911198977178671940159524967366922936259486208259123513478947603388336074534347147638919006967394736146072199445765035863362481745866241771283567389848859702249920877770461093718698036383180209741530792618726392023919462481915341173501595995347967743534438055827425783712025115970134818961418426919382812215728887150745104416579457493519631751659601560434442360769938495518238602671813933735200235030810606676641871193230472270129141417572)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1458260478077281167456000358158295342072601329595737402359110478563151231791227688454462053042586395475031009253822986331281591846859784986328223554119183,2394612348603799199958092003101398622091640881579042324,10973488209642860067660533920958756952925889974877648623981594035004954,90989004122520579011121121537226811674958311466524,364228025445248041377728328789708383780,15527370857260582,94858960734051872948859487319107372499902655679404701445602489200289323,424414304846078211800025271129877230570906239164266218686515366128871803176450582128187,165904001393457103936098408073164463991900363657732945978941,418833304224040806729254560148417011103961127996366865287365373632709336454540878358088,1041729071504341245634123,121503834854666348109,126764681347112183374,123918058929422542423,312783712459073896198710844733083151339832288866,124314230557874660963,8451413137669733559842219621,244591987909763624186192053007472305766,121936281575574480496,2618704654810808321608190639501077474772907741214084436064460238786858967619877736440377811520034524573424408434322008298319896816334055515819,68800059097207241285037682960058,4736601158942535139664857735437189195492,4736606528769869814110629977566932477676,303082807363423605350829432214898616046,11169723505434981692346522228479515607033309461657437487382392841977,1388946821476132715954774103739639440394952815956321326069701577673786443114093365875839053830788389508677223891234092440264720609407307360436263091021588,128942321360455618576205207012388103020993991353591858218431809830380465064979516919487827599726190098882097132201799965617476280063332659332670753153614371049001629592581707269277779825695565505734573,53792767792031756987530629334213597634136041971118854368779068840203165112756546651191378809221978916072967658405245585745182532623511529402076420329703165758585746137131004,3522571326086535291784245793993018516532988130260395513355944903797014767458187459998164991]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 326264041393556319838968533561624342014974504829892259176067260487351236226665856005106657730399264083046397111182110788037383423510851493973868351445415132701379332107597347185877707595199980451414058315775414069077835665103284179041924660730567869880274752786471970796021086138570709937262543760243858396808549294297101322792297725311493665518036829827770055477727087047472263616534154985303325698478882023344964995423684032835955533530647439935126276251923882177310228703016008970258148190802231148418660251739557345971622153061259315791432267325722878772394319538705370189038613999325247321194427592143005932942334357052426025730568560407354107707778924866253358078292887388426707220604516785025216586399339340258980647755912447474542616852088784087446089189304853818601878111290803368251214854634838727783599838532861375460088040039289704735143280750389446212371498479300193193752092508662999400579531465295954084295727618565732806069022965169179243240272424580067504252154651434480053496299130765734038681559443471094108846817087759211544818234042404586293906812357115402905440986684070743519510590395424128106418078584807880635018610345175820615166256202291082536712035412214669593767971350188093810960798277818846200085749674835126638203391875043111582140314192332373310523875229602603036317627106909518980245649798121646347777389493736380559552418854020677460820158483287300341040376735588769820821589099874394117998669522320245130887367803669320352866864547811746420631890027464895419437513507532218427757382537655439749637580459570621350656030174449031670201009299173125648932204050416850769773722888489583082158667415473548434271097775544715476070994019630090340897088530169591572438621260417126753301732057706912513650753458317502365837221877865864998831216001197169225104092506876750430273333621579821567299388492974711328703497065085632220987007648994454087529419073329914081246383211904257898588635209322765599612951825218422363903727381949931569832591187721704456647060510344967906158206809750412128007817670882236086521584121616847624993304635168792988508514746646178488872620426934696669331117648931852113291707813156489234835899190669700815882533051025095034735327551959619374556808613050791717254805418245145743642051758267150267577525450269493110860194454237496369816799793338248575268107674919929894959861275039839952970894092227911697930335092633091995173910588155923645154256887032409987676341473841311592910398990095247083638722624492426071660053549067877059798182563760547078737916112978398990992897607424376162983617136421934085130519541857852880762665622362117997847817037457583893316037444892947000058749890280451758296877327054257075093362165119940291791610937480227864835692120762169626663506877197175747868565742545785099451306921064467617600931511425449813271373614716662318377229198930316319262468)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93417811408918124475337631684170961810466567775571079142526514763706774638435950862232178478681896323279484551905615148828219183607960414498,69235813985132034476676201392420,20402612520,1870148249897,70581075010332608579074835458351,15623750214068530,69235813991036703948119510985022,4736615763168766612058005986942802569537,303082563865569638664074849975632406852,14730843690871109,69235815202176403069772645083463,69235818830280045900932190644554,4498792517521652513444419076240152013141,14590089022253398,15623756119845207,121900248380509006168,129132833113,329669233399475295934678516137870141789,46710270302,14827588903348586,127596536656289442159,249914985150582943811691784691282258289,19715303693885518870080348889796616168854800650140232058,2462921061469408071349604361029284936403878695512443,1038482426519775446149517,1798197324174,1804102904207,1785849227664,122296560900822837649,1051739561584473791113618,576495316749756603471949587488778660,8451390411280832438460295609,1038482372476579113150906,1845986109883,1857798711740,1031694024579704590019020,2463394331079943943699611952078539559801527304563149,36843219267795362675362925625846765180791260,294727840996886766618170547903805557081420966369,8451637450077511537241467365,14836409692432870,69927251863552292394157164571112,294727710328457868977800577967956303282427767278,64551321932034152465048713406964,25151445798269497118827035401333238,2463369707861312110425965776609494076140656009521655,111273696887662824237560,528804429267223776993690056063560187,104189840918575373724156,14183886561094141,7797591313783968365660973567]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 53548734572014764323111866175616182313761054752481924294155788901525849675819448801263417459220570825332340526307050188182214085946113970563176360226269995060912484133258004516359487030441233596611511305248314592268335779723254298441603708004180597253511853841328911779542665653634346690163798933575170536105624407773467345900937098053567143155748899135864734549686747171925389808069191538067727427881474870728000557201805017078887577466334228650232051655314479844758377528268052171743231025826053668092866807978312009144053485845850716006268085313953243939908390220696906550912793363581712117124441747929603234890438282361748576810388286405971322526871312866759916311794168835726796505268385016698435714022481384795655470234863154206494521879691802626287033462475870423761368107052236831728792717766243312844388303140888572521184463018808362660869503483373521450869186813869019218391820171402488478123612444057651567995406115382596036024323285096789979735933450917390806586479025393115100147348421380193340457006472593150187615170111999684337749679288313752882355054588002196751081874654015920491423777800044391405064525040862625959420763317023607970115726835401752874011512372238070072175584536279601578735452402754172862036119068568431647469517733068229297231167423214636329124812762654867467856037210395873988502777196728432975341064690580069360462291483478202603206484701575193885797506462280324985199339158672280216965415345096384606600214473018958827858446021828199485103421501773152847333610131543577381562408248123132361219482932405629600282621801524386181870438915986229286592893626532966435878122637114081201245409211786311062113382767852101723147339400678783271126544532883631214839805106600695828082765160962558020359218278760599527199029957131800969108955648653947373291105044630684977949172708137076831084183689044144580988120080284139591855070795151965789789525386794683849430654209608588395724833826523318443887911388787274331933467370814454350768100294687318456349092520841883200514445342447314800994255987984204560745498876181983237943958743455114877987221541961586381705739165694588612699440678801832229103608811979824664386321640207213212071795457794459412361473138362130566882915767784213265838417727185267886177993051518406650201104565393997021233442939822586014155107469640674164760835604051248640333512409968835635267664367728118351876405647350921518130481917410318615284264780984445199892875954075686391167410477560077676031293566247607964286988827747271745075576523268743839903552900793027600482419294067711852395752480241520829751699249636174481900457850739286513743016723536061743546989503058711490727530490673795035565671741124811186560654196691268194920049311950845142298894021996549273780569129069135129969301201089928940394628326711602545162646852278219621086742597115327483149813158195768245510828709831179718221574458019465988337410969349309741645915896937668821773254489027097272540100816223584598964572889568672913427429)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [528966688544052990357134410631981573,128386078372599278087,274454940333379726998612571,123918058931033352797,4912455596463784758257938606686,303467979844908465599130211,69235813991036703948121926904420,8451637449356935600889211493,38682441475266792854423040459743572257483366,29857420400348812579478538015910503,30506536735829361033118351235918440,37970849813664483375029323816413802,29857420399141067405525622757698155,3644650234838908665829292255855,3644650234838872628229737818736,4991683760158784831759117462129,3723878398533908756920509672050,4753961791930654664802058644083,4753999269073784576075503774324,4753999269073820604872522738293,4753999269073820613670763244150,4991675297235325671585865280119,4575694797429831507103957068408,1762224024188,1774036626045,1834173508224,1881960852097,1894310390402,5486784809631421341623958743683,44785719597174923942692205560670852,44786076203709068153779755927022213,45435113311025921607346067968174726,5397653126802873961831221799562,44218168734806821381909232891013772,7883151592712914041070693007,45515886342906384077954306606967441,45029465118952888198867122942454419,4482841781572202090898263411151803001492,126332283006326483605,69235813992955435547764557425304,8615846824533484254498007706,118693294010553805467,119053577582696934045,123125280256248851103,1363491687994654929818961409640063685964072425950558142163167906,554523564621893003380777224298441380,124710789224084613799,125539504332078918313,125539552713275222699,4586521565253371375722615702271308933806,127125013299914681008,127989761602974460593,119053577583770806965,119089610778836282039,7991968198422224904444127930,2446561502400708388580451456533089154010647420316348,120674974607915559614,165313915777686151290073775143538947799840319389674131008194,3049092192575986951805936803254530429004484,2967424424514961720574726897470906058255047,3021869603222311874728866834659988972088010,7879798859867561728193735373,281815159004980933183323050765440002766,281815159004980933183323050757386939087,281815159004980932740529128797250005712,281811264752620426047860531181550578385,4912454387537766925862673230547,3005544026357473576047363135114132470999765,3021877579969678622293605116270857345149658,1327738125577743312779859290998268757343849352314044088030702312,7991961705168306560635382508,8533844406189608695457753856,27720473542678684917594271676738318341407849023542570434949780361707629318,6141343851360133896503157656727496664767694309008421528525393380199993721334539,294727497991595566068328188764628870408226056973,1051738321682768973376277,64551321932034152465048713407258,8615847119681389467405232925,68344497162750221343874805246752,29856974733472189069246165476158243,317876058045839865010221306329915910777189346084,20712692049993411009344568846840323363968273220498467624,165332871432365451564684941305585397709162430101485902736177,528804350034225114711421344706308914,8534839054684247048303487800,294851344444254284824846961162718391932029086525,35536604094595250968443156842621759,70580908382810644895949970025282,559878120758468183801602772959046472,298786750894781799593531869921193022049281190729,559878120776602071095822210579639114,565394975812547989158280073147689805,8424816769656296485252344654,8478009210553350222332930897,35502558575447011871031264880881769170185044,4333295112612308055039073065625939192661,1041729107541934894623576,1048517509358860717894489,1327893502873184906148781245700821669083687278591882826380061531,162077407919496846952233910601652842746594961856949131520876,8507248038050141200851741552,10927419116812714071583355400313115141856390855585378008343706065360626212307590523785907517052092637472425372766648507333160971943258474718717647782391425909,4565791277115548464904764074892,2604337348567827428574917052485071349235388896390032,1354808666516445528244534307616977230412156633218492542608321429,5689302969966419132249294897288446872964156615716639091614,51297048954964733544243887297360844342857235848892412426836748839544838099818359729,124841914813893181679233776985808040954874899943466887008197126126310054884680854585584564,4565832383102406774290836892597,38944762048520955705412350458702777,4722649634814009722272059883210698730427,13609997211006089767500314001567217160038047202532706495421,6262751421957509983001830519982677707496378740157167933973724548368107640564674,317876188716927786628867845950215517285981268931,38803245692984348953718776250015560152558534,20721706229928632769135362868149275509494318279295413198,1333913466407802010691327563514784563214891461863449463909143806806717066932078921360584413702648027035208175386548328349946766442501880283450711581240275,578212478032840907416926284342537172,10927419116812714071583355400313115141856390855585378008343706065360626212307590532832606456611337066991579492802629897680182209130753156397385885234382351318,28204924970242108263556675274860776202282562987586854101501780567900286219458091287623820749794,570911811031784087796875900380326883,4722653366836945423611607140072548805605,38772093087678734081890180005097944737812417266275696829078333341934153398412320688142047077632371645511279535277562469155619897191411,424463082234723838474070335797095993970890996449102871482398475391486923065499042360319]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 26975549896049497399485547922199216388128731125325666109233594487223543753713923032525926266542339520172641875524153077846736858274884233017660708257597431431345446321964817027971005877727752059906992026833933320655067051806288334372509381045391410186618719308255347984990157976252219894574554374548925287805966235661242457056582743348088934721455106412008034016626364684712361857976802166916993292497816295793647606779039819611947589181134168025324629813666352996232807337411255811665473209736563375040268924995184174032668299976456161237099704752558591132962891359860452255444547525385459931378577453566141953831921360744534900368016397489209808453464093036150211412421515180602546838004596183634525447371384155493973266151472397302019447925823033257133801928991720959001059494843199003267052178584806976000557672631341343097944493855499074281581404354316753827686266092529184855951891516742840354988246449469594200258719689850106859106365652989805142808120425788709879679977509206718448626885125458636339485931948538538544201527648273353222039584472332153436582017028027691513669865739627450825607270700932429208626221442783826416470872987564599740532038448655208274973320098794196538524283379084225665060788155141326462421307906102550090134832549155872285621031782014543345407618456407954681874237905697881702382526365400073160040021895614403313782212111207271561372738913719180779966039464773167628129525285567562955006923288442483536102282852204443846734308326840596948706102064871653303515689126601531852868273584821160117079584003017918696215532711699843382226296430211693605857200535201278282361800902715648540415786743743040627317825057979748813923605791785202046960488594415765285122675531182733821036526344868526018057246025831690372086111252574699129680558896642177315098665432294340491122813707831276563073910183067424602592294739732591502028574956365929964374733677683244510465658456986417977352245571739778010261604962258175891828462334312880785115616564406596256213527886612693788730975089890889706234916673017881321225397871339605385374339087881894929554854896761516589870449331005724045796535200489854956704960775367151457651472367294794958289434782674109597507922196665669091572874129648926779066597527956435204725042683787351899885564388326413210125147611804768770746363763808907270594463144815996248093532601134152980782999148731290540683229547458494791537153441465637684337889736771230389630108245906262999858923598656142584611556276215128809749052350743809704532395460016680034452786735330049987769608737506057840514981485355948165709207117421944706608072187230813562114359596278433717195641815357883986400651944686356021287911689225398552751631433439792511278309031056366027537790576791528929845966653112013637532645445727534227193481675663762327183321105659427569288022468633885038284361369964983272987372478335622222283054994622872374758334579231920780700421744825466579334980374750997670187215628257562918312231871954666392042740744230117285944238787655451536210990303017813110328606025600507058578866041619025076799604583088062584012004870509115684010053180763683965896880689524797127482210351084977589451093067104838101083665029077309385487211163325123380695326360798308932653178023835731742083100556234591822367466210094035493165535995222632905990592886221728142208949499776294916184375942352450544381627613548774131378962006216933505107670043180507294473501441572488417827294200733709378587749255098)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766330720687396234763624229790458501609437552023350343,2529505155020585054420426091329334014980313973173404,570911811031785120832558426624699609,169752217435575359889763520031282538038665948287669267508496,2482851034688887725354156542924408708410644,11403541431752700741622058834298333740790612392051511162505895752755041995230066244671586851593638318234006884363159566577819890820951319,69691377136631531492494957653272,1860289493077541183112230420204612648090593259632147227087921535929723983260396835,4753999269073820604871717432617,40242836246226749388602029670444330,3021869602897763608088399082635996689444140,281812643986190080376190481306280537397,367547849714317154178486036694362762550,291119349327285688964126331931430333752,2314082280026759870725047651201911092260154,8615833542823565050775153989,528867088849924242708718820557696345,69909260629505039908664060521851,51297048954964720064270553722040947009349692339077075608264537569258597548013235590,64551321932034152465048713407900,64551321932034152465048713407901,2967430406040942752696154964602677319806366,294727508881296651782230207650188703675646586274,38944762048520955705405753388936612,8615837084598515163938794917,554506273035526762797588609878535591,52141868038040152018414628315709564095537956833403750881852657458234034601146297773,8451637450077652281172536752,559878120757253355600389289494293940,49977945474373227386740201484637577609834947884300340093876112381994463422062898641,37212167762996407835445112244949167908138452,29856945022911246220119567628676566,8151539913789796376506346969,4736722380605930410362078749169836010971,1048517509090578806648289,29856964829951874786206165306420707,281815158975264327168581900466495172068,249909548930010604531152761171725692390,766338759793916995195297696270913834044454679795052007,4736724327756878534389499069343697645032,51141424387029780577594607893509167794702440989501791508767717846638202853582286319,428481767844603364897481186263838883610623805178692277940587543356068515316055379389936,423067292706539534932791266452837269142697756170257566879340363881899731115666579762673,18190299542380673017316146062987551160936992064091537531315656793132700646098159097721546359287282,18690921503924636317877479275371039937797000936518878024271994669966033394327996726633178098413043,18423923124434522557578101562099845923471662871224296428028614468988255928605416657880307837545972,33512898680386572649839344174612189499947174008628429214678754543355663399299533876725,52808830472047093292535664200152327186754054433371350890283370777320003498437357046,427146182979388924766890990649404417721546401916635259281330503595383590062792875552247,3432042893962904550465135553814797660074674230912073751300306524261296158314899293251677688,3499585241927843698081335448275100943754221343512522295944398800221359985652249322705759737,29856974723800044570451415052889594,721433389630262100567737136416809881537486551694716411,311845492357907758433771942418322476365315386876,6277859095411388789439693139962542204896224652648987340287]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 296928314274602888654605365583153712629132830286048323369682779957109406429990445504793795786861458190359113728789545186994759148779127360697843674779816538253457649017785028168255365210382811993783435837222876227482571714010787766664541011663866453995762970313570462244872492089119251164792003464735374674519145117528124602507022954230853370937569158311904441800733730400923240316280360377468473760341054588333664704923993524168820776197849483856675956274727929239554464777585084856682125223125901344459135381827188832816068407251623385791193806268032636029042154149671393076916513042790837911902608810214992201051227357683985350027050647837928833991643395605562860467732244644286162310501475037583163783441535391845184025852996768450697716203793857400380785431902587066175176964163075851588752720086640522465569148311342912967369453988111367919613278428795648734962401155373628619628772674446970497498675357971296354494656463415619767902693710046962944381588615353968776070055564253367623149046668152230508131915477561485551456810532216702722301837640328415481924613792876713430286321337505043982770694890871249818723907683314749641576251058502579742318353377279161157694928436506321267006085481224208779105955838842476522630763370783820464154267193133781854771278176706422095976042341078136727032656558867368080817020400979704986004381284980334232672528727340427416003288649730893914840769583132617497280508818558791491627702880634971279115647809150485565156136899416295401632233433605250108708478466283761205760529577924152081049443439946003490579446444455603649188234347169375746667750237158835761921688536672048412583561443550839359538801090435819520133317214608532595279770986342022653356467296780689549598632826742090528517435065453598661677252188461142126109562465810977744918399982397258868574277461257451074496113553619807627036492846177693190546887989163281477569071504434628631773530520887723749220324535158538780737347818082280606892425732722943768563051736955266605057696872402240139262176196223975846721280922906971794366550185602349066295876717892649206412738687626028709592885415050708499590519820303504893280165122050265929245235485295795509856353217251736030305437819693011195452824017745614444803681919191144348642194299781531268622910605153835395240285485740844422893051117217086730403752857160818604886315160460485747219754242290374526242344258792028289802348587485035696879943200721095310499108662397130315126721593570997296651421693405803073460138587178152003855053383823476103041190094345704464454458785714821826226714349121210125045987735871014616458095278241175257816432421370514046244887192608342762139385092335546267407292944396773588973335519029375168707583432841696336152713515678539616437314883654889589664813342523983787191211293869821295870653632815295403113620470551097298210404281206510860386884705275943707921104037903868350712269970688156299821417741508682097325335536348864706699736657946152546089977582384436854375223656931174380493063611486611695204905995135539527697122860921453343442749038196094507610529748155640080741175611233613825390027872927768)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [281815159173340778526134768148231237178,281815889340086509986270030249277533850,3432042954841753387876498459711478738242428663892011271855807413915269052090691812004572836,4912455596463226243725028273830,2967430405716394486055687212578685037162214,310488515596327333289456751132437128836902786405479988630363062207801100767416920716399448211135184472521141110594848485203180713469390568,40891863462119040783928672781086445,2568159390165337821244900013521345624661177568668493809852493246057540891567764655407217168330103107422013622376445409788969438630626111631095,21038363958127961132739560203671218178259761137243501073591142671768969907367493150674094591176003802696018837621396864545109002379272110139879170,2568159390276244609009732607904482192026900916805951292867525909064360074792349511134259097088017981858049852382614803427920642770084665863946,35498353562520027586880086589658481832341273,95651750316780996717471021511138504811154026349692083247031384733615636388331918489581660092816255381592534906730244173960244300521641455542,313496019307292214507434083681804885822897652425353248273009429450383409615205646412010811472663863972048894578829370868338431531782614992,300185785167951826546472980993102647181536746858845167293699442801945660669546715152129746188537167827878699936338264703931912050524139473,40891843652658051479112226904387541,1411860555731405709044866431617432634460469310278622779596284882332857231180078207555030057563320519873551789446344853498159327034118176412050414393995224,313496019312030663691722585639092214750876555238843253040497397230215772179732587123592691199538820232480773740616904676133798964107522009,21245665338858430266267396328284590406080932005857017710083557227958229181611841420562850211361974743439010915037342194994722011563509415281799134,313496019307292214507434083681804885822897652425353248273009429450383409615205646412010811472663863972048894578829370868338431531782615012,2459866234949540064524629167874774202354327159021003424163714081397499826835954810000198797016513740927028267581686178673701838403041824452581,6269163201018734802550504478775120028887794673397582272774130893523147929787563228601232553511525986751995659696291140885238348242636142513169215462,51356984942745475502493732690125783276648813964472993978565680279741627840826955857863923056083954922432104423407328633465666684398363972880924816814055,306308804757870416754717798259095322732650867480337357169423969695371138813781789869686624073114189391005822976589283365585300697722761192,6269163201018734802550504478775120028887794673397582272774130893523147929788446692580123764631538204236341905052889165161545849660268815159438454761,20562133085635814649942595263838504704696008827449350581789468823929017016446902355098275251894348286568669999660319943408876200875713590225645546,2460153063814204719206915671184790909338710991137006255771859603828912803240517601829528087359344054126845251273178272728370558521561799831531,3072287947094918131698313621030143004819054810642235868492503501827547611040011708200953048671493983010886331000834558667159962234860,1707300773825577392882317069283702200976517399737490505900560168947750578109077541424096205733050264427659166647559002528838719523185535018446830,306399670689086144099295902048738059871779886396171573430225456652187041183281195832604890114351034253259230681354910483441279838822969327,2618770896907563414093606280849044167921759098965690621529714165332520979462427177509203836777149554417898278393520806663256807029358649782256,6269163201018734802550504478775120028887794673397582272774130893523125697707313127862374112403524343267270316143192391693531752735825347269902839793,3022379892600743464225902165715567498157198943285471170139434869376484427499510446986233509361619470605133289203529294374238427394034,37148398487839732755917023944148641720052866467011021577337697547581243483971150615362238499691369397827824313716484456445252361891827,310488127422570156375376410154451348805184305304289436016042538340659814720433827928812222614718329892980207475825313888703124657087295476,765278711061857275701965878756728519151342123217478304781998400088272179895912247053512464854093303605336852605190992420421695731923180329218037,765278711061857275701965878756728519151342123217478304781998400088270370423554174648545020077237248925040752840322987415305877611912643859296246,2459866234949540064524629167874774202354327159021003424163714081397499826835954809999732900412427372737116530700607882230182974644935073050615,765278711061857275701965878756728519151342123217478304781998400088272179895912247053512464913958603012102283714094898647142402044158941692276728,172346259249394608485098611297894669319875003948875853935126684025571724477394879423285549830086608792931955055907494892706319921609689621367217041401,1411860555731405709044866431617432634460469310278622779596284882332857231180078207555030057563320519873551789446344853498159327034118176412050414393995258,51356984942745475502493732690125783276648813964472993978565680279741567132424073251582909292985661133507134805683491540993589706078023483310335357726715,51356984942745475502493732690125783276648813964472993978565680279741627870471540285133265469707089940028394386486703134900208973021288204934993194102780,6269163201018734802550504478775120028887794673397582272774130893523147929787563147719746243493800889393697059170666152874024218421889334058915311613,313496019310676821067640156508438692200025440149274680249786549293120811447010604063140725563288832729500236837249037873906551126300405758,2568159390281802133147056714881706328492475328539234421455998989619542283411788969522831655651317354510023579964504848701331040781639060926463]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1032751507349312125168186434919606202852006121617799900187274201713162225607300156178416487835955734320203737409311690356281837664366302534399138936137504634257360307371683259844861565178496319128582203887592134289541889526669481761176629372357163247374158704852689196938325055450626829848010522479785271715701987802102507967279345825396188770813875940699698438960598660252887946525585821626555070006722714229585676605755818456765065698605317537092660241343124898046801968545023817638621279646902766451627129566306403325478890739089209529286314399053797065875766087033035215739266281511254987004610764014584859098185202646633228139929269510268889174307732875907101950208500203133052166464857325990668443238956623199456252261474993651824381938429688323310268736956711094899273540108166453630565290273216578731825173292977137921354301323289477202315349692786234558394117761637236432908942686648826800334813893633034921697666289507118023453150130890641779282944947249087594928773340545168578552996046467685892320551014012884912457910288915096385876899805727398910042542777644495289470189405382984356824944876356921562577385089488343665148377786886342785375383863221508408762004824518149598407795360726085640065415560726640055875745064884804269838649637828416927220086254511381777395863553492877595679373412237025697639082870519023251009267713228553605586098644289487873708724229296725066548462249337386085113532558660105860474664576325798588095420339003780898809279538246306346923665680142296789469840937914875851704971486610743399852493234300336797080572711919998683274067270321125542732477666200336762590044657720238819565235237900297109470069284083569015635188815299934243361710559448129076766933397943257110659284372037800558442572820044161741009404900169470997281026309635512889164102941123245036378145304707398938787932167213836461314028815134812533095587311594808199739516411565494842813036757987045952907826184674419968709580286324601394837703070341208739824323326602452403172437602054169898549853112039142776596384687755174701453615413075214056608598697691770884746006096320592202881647230297222305886099221599037312703391228717620123870091224443905062560930601064541436696578883066613500165275045110128181251290920809559302544177956394663773874445474048914446857172529645804427057125772651327868273728422636402104296470233110360468802837597913690991572637427893974549262459067540493468015513461088832107499234966906359692128598496833415657122671919458807662202294112046719014130642555066032521148145591259138950387472690721254242249788582401191915114469609372343959984623993784512323822391301164545342662142014938168146140320085781100856156862595995829745758139740811549144804221253657118681252267928913859609915315262740956287953876305004573329879825472943825611925807449558350248616150984526368418767798494592394663962207842999005939889479698003160923913431562216748242834502993971499911974587747473274396480175952898107039486164785084736584694664480945547925212560105959650015046773647643905686543555200558495554028840801312283009273814767512259029089675752584291407182495063008067527641344626538047324346599447189063446296121416046176444796202671803992948)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [169926009055267285430704999606261411482531125831103203612126506547201991378517872661406708107330478976869255599401080656595366117]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 230 s16 12288 (Replay.Compact.unpack 230 12288 15716806122196052538039941717766606125295413598399548233182522387850197696341890737444109424186494690931509340184681160019268604425223882384793338163476885009678328857401460366753592602813004050951001326307837846572971916642399515197624295583262441255413984589734609675390322715342448468480029416063186992270905524322945680481629189946998312312020809199493963947157450059878433938103793934342977956652674283424013676623519571162886321890853210284105497313977086802919144677437609512003104152851049549443784478162986327986604601924802868704626383508088460814040181786451979503411368982737936811680957832956906094496023487211795609435390100455391095028420263690697190679779562680795201310737860715985542978537976380765869123145313933111370651078082223606218441923047023306950102521390900045703778495037669462814547989339493126705895799026701675471092982155919268019446278717235754060055867304326707831033895241310465179794662407084884738365500502433437439265314385753135569818562064153807571196998187495224502005845956001282415265068694651756329654749060201538443208875281794598702754110071152426335145958770390399298730724974693704931083462126783113433125263126637867899413363690554852613151488328801314502259788301615921845100324566238160712113604790832519594554284809193301729885796574044115517878005412756488042801773677462855519602134448759552949)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265652420666675481388225923781159979671583412548317261696193266248 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12517
  rw [show get s17 12517 = 3618503058265652420666675481388225923781159979671583412548317261696193266248 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265652420666675481388225923781159979671583412548317261696193266248)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b33 : f 33 = false)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b69 : f 69 = false)
    (b72 : f 72 = false)
    (b73 : f 73 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b96 : f 96 = false)
    (b100 : f 100 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265652420666675481388225923781159979671583412548317261696193266248 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265652420666675481388225923781159979671583412548317261696193266248 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=66 ∨ z.val=72 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=138 ∨ z.val=144 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=192 ∨ z.val=201 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b29,b32,b33,b36,b49,b51,b61,b65,b67,b69,b72,b73,b76,b77,b78,b84,b86,b90,b96,b100,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j18.mp (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j19.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b29 b32 b33 b36 b49 b51 b61 b65 b67 b69 b72 b73 b76 b77 b78 b84 b86 b90 b96 b100 b102 b112 b113 b125
