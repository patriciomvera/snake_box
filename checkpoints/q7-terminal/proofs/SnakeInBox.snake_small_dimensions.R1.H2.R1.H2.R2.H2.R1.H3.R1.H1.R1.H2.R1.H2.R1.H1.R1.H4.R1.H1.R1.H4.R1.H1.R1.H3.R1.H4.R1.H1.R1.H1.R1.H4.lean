import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 4440547) (.fork (leaf 39729766433) (leaf 4243765)))) (.fork (.fork (leaf 70926084186193) (.fork (leaf 59929625501773) (leaf 466329117457))) (.fork (.fork (leaf 70926889590849) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 52615184480) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 713101823203087120943374598160)) (.fork (leaf 4309325) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 4210995) (leaf 107211444477955))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 140200551768223)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 68727732019293))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 4538759) (leaf 4292977)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 59930162339885))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 689) (leaf 124806583574659))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96211495673895) (.fork (leaf 66528037642281) (leaf 55794309))) (.fork (leaf 4407735) (.fork (leaf 53332555800657) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 68725987057693) (leaf 38118957065))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99509627953189) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 95119231787051) (.fork (leaf 836910939368709852820780105746) (leaf 139105066770555))) (.fork (.fork (leaf 95115071037477) (leaf 4407763)) (.fork (leaf 124807926014083) (leaf 57731273482311))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 69825498701911) (leaf 601))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 70926621089857)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 67627146567755) (leaf 119307817394325))) (.fork (.fork (leaf 460020114175) (leaf 69823350956079)) (.fork (leaf 44535523155985) (leaf 140204444672183))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96211495673899) (.fork (leaf 69827243663423) (leaf 113812943986823))) (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 35737953542185)))) (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 102815008776219) (leaf 28039358603267))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 4260137) (.fork (leaf 4227409) (leaf 58384681)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42334217805837))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 57285435) (leaf 4407727))) (.fork (leaf 62125695672337) (.fork (leaf 4325659) (leaf 4309357)))) (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (.fork (leaf 124801751244899) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 96214717030447))) (.fork (leaf 70927023808577) (.fork (leaf 1124119076801887445821395845190) (leaf 128108608430249)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 53926305) (leaf 826977195171021643198180671502))) (.fork (.fork (leaf 139104664330421) (leaf 112707257344075)) (.fork (leaf 48453926946) (leaf 129207851573347))))) :=
  ⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4374827) (leaf 1049843277505555235159850156072))) (.fork (leaf 4571561) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (.fork (leaf 57056031) (leaf 70926889525313)) (.fork (leaf 15940131898786537499) (leaf 18143082831881))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 4440533))) (.fork (leaf 69827243728991) (.fork (leaf 66527500754985) (leaf 135805190037703)))) (.fork (.fork (leaf 55614063) (.fork (leaf 53332690051161) (leaf 42682916941))) (.fork (.fork (leaf 53565813) (leaf 4227361)) (.fork (leaf 57465681) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535))) (.fork (leaf 16480603444543774819) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)))) (.fork (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4276601)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292909) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (leaf 4571573) (.fork (leaf 623) (leaf 53330676293661)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361))) (.fork (.fork (leaf 4210971) (leaf 4227437)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 113811198697607))) (.fork (leaf 444985893593) (.fork (leaf 4489679) (leaf 100617059377319)))) (.fork (.fork (leaf 58203051) (.fork (leaf 4334095) (leaf 457201197817))) (.fork (.fork (leaf 70925010313297) (leaf 69826975162455)) (.fork (leaf 57662313) (leaf 68725718556701))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 9 19 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 464852542219))) (.fork (leaf 48051224604) (.fork (leaf 4292907) (leaf 137997233119323)))) (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565))) (.fork (.fork (leaf 140204578660475) (leaf 70926889607261)) (.fork (leaf 117111747322053) (leaf 50601672770))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 911196409186092210184164016208))) (.fork (leaf 57105189) (.fork (leaf 35737416622125) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 4325729))) (.fork (.fork (leaf 45636067449) (leaf 69823216672815)) (.fork (leaf 443643552467) (leaf 58022805))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 24 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4489725) (leaf 4211071))) (.fork (leaf 127007083520135) (.fork (leaf 53823291506) (leaf 1084509830362490931464203714710)))) (.fork (.fork (leaf 641) (.fork (leaf 128106594902153) (leaf 69827109511271))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 53332555767837) (leaf 4432411))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374813) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (leaf 464449839883) (.fork (leaf 4325697) (leaf 129207986053219)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (.fork (leaf 56630687948871) (leaf 95117218521101)) (.fork (leaf 631) (leaf 437334549187))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 4407711))) (.fork (leaf 76425118900227) (.fork (leaf 18143888236565) (leaf 69826572574823)))) (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 138004481728715) (leaf 105015642808479))) (.fork (.fork (leaf 124801482776611) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 70927023611969) (leaf 655))) (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523)))) (.fork (.fork (leaf 99517816021045) (.fork (leaf 861672762837928402911926845516) (leaf 4522457))) (.fork (.fork (leaf 56908557) (leaf 48856629288)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 7 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 4432411)) (.fork (leaf 70926889525345) (leaf 16079778123998781467))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)))) (.fork (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 57449295) (leaf 106114751783085))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 56531679) (leaf 4309265))) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 615))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571527) (.fork (leaf 35736342732817) (leaf 4309361))) (.fork (leaf 122606352326811) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005)))) (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 4407759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 4301323))) (.fork (leaf 127008023044231) (.fork (leaf 54494462076) (leaf 457066963705)))) (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 645) (leaf 70926620696633))) (.fork (.fork (leaf 29140078370853) (leaf 66528440279095)) (.fork (leaf 138005018599603) (leaf 57645927))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 4497955) (.fork (leaf 4587977) (leaf 464718308107)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 4210987))) (.fork (.fork (leaf 137997233119347) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55253571) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (leaf 121509793849421) (.fork (leaf 911196408632676376074215096368) (leaf 57088803)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 70926620958785) (leaf 67627146567723))) (.fork (.fork (leaf 56171187) (leaf 4260193)) (.fork (leaf 45501833335) (leaf 443509318355))))) :=
  ⟨⟨⟨(monoC true 14 6 (by decide)),⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 4440573))) (.fork (leaf 61026049810447) (.fork (leaf 69827243532351) (leaf 639)))) (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 4260161))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 4260177))) (.fork (leaf 58384685) (.fork (leaf 51944013910) (leaf 87421443301511)))) (.fork (.fork (leaf 4210999) (.fork (leaf 110512261111943) (leaf 53330676293649))) (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 122608365592731) (leaf 16228362279233740827))))) :=
  ⟨⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 21 true (by decide)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 445254361817))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 62128917192777) (leaf 4407799)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 96214716899343) (leaf 70927023743073)) (.fork (leaf 55958169) (leaf 4210959))))) :=
  ⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 53942691))) (.fork (leaf 56628003282983) (.fork (leaf 134705544077493) (leaf 99513654485013)))) (.fork (.fork (leaf 4596271) (.fork (leaf 56892171) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 1049843277800734667185996464168))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384743) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (leaf 95115071070253) (.fork (leaf 4325755) (leaf 4596271)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 112713566560333) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 112707257376845) (leaf 4210991)) (.fork (leaf 70926889394241) (leaf 67627280851043))))) :=
  ⟨⟨⟨(endC h 50 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 34637770743823) (leaf 4473301))) (.fork (.fork (leaf 118211393167559) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (leaf 106114751766697) (.fork (leaf 67626341195803) (leaf 136903762026697)))) (.fork (.fork (leaf 4227357) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨(monoC true 5 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 831958574674898568059919368264))) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 24740957888517))) (.fork (.fork (leaf 41877512257) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 13 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 35737416605713))) (.fork (leaf 119311441764553) (.fork (leaf 4243739) (leaf 56351433)))) (.fork (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 70927023808625) (leaf 55827081))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 55024167) (leaf 4309291)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 139103053717709))))) :=
  ⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473223) (.fork (leaf 53002939) (leaf 4227441))) (.fork (leaf 88521357615255) (.fork (leaf 467805692693) (leaf 66526963769417)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 138001260044443))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),⟨(incC true 2 4 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 681) (.fork (leaf 62128917192783) (leaf 4235779))) (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913)))) (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 68725987057741) (leaf 99513654485043))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 4358465)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 66528037642343) (leaf 100615582834823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(monoC true 22 7 (by decide)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 16512158879041675419)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 4227345) (leaf 124802288148579)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (leaf 70926889590897) (.fork (leaf 4407751) (leaf 55990941)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645))) (.fork (.fork (leaf 4260175) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926084186217) (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954))) (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4456873)))) (.fork (.fork (leaf 58384765) (.fork (leaf 70925010083873) (leaf 64328208916533))) (.fork (.fork (leaf 470624609051) (leaf 4276531)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 61 true (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 463107498759) (leaf 4342033))) (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 4243757) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 41743278143) (leaf 53188935))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53328528777233) (.fork (leaf 4334095) (leaf 57252663))) (.fork (leaf 901291679798411096616602468428) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111))) (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 125906229502117) (leaf 476665144109))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96210421866511) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 827006209981051255601953849358) (leaf 472235418401)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 4243755))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 58384719))) (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 4473299)))) (.fork (.fork (leaf 70926889607277) (.fork (leaf 124808731320451) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))) (.fork (leaf 131404458745903) (.fork (leaf 26941189365801) (leaf 70926084087873)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 1143923699357457876775989264462) (leaf 4465183))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96210421899279) (.fork (leaf 122610110881991) (leaf 945862961526514563876414799934))) (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 4309323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56695539) (.fork (leaf 4292929) (leaf 54712833))) (.fork (leaf 137997233135739) (.fork (leaf 4391293) (leaf 100617327796375)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 1025081454921766890906921844766) (leaf 70926620958809))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 4522393) (leaf 931005867666333557035696324664))))) :=
  ⟨⟨⟨(monoC true 22 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 140204578824415))) (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 55974555)))) (.fork (.fork (leaf 4260111) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 57809787) (leaf 762606125262424593148619816980)) (.fork (leaf 466060649233) (leaf 133605898084451))))) :=
  ⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 124807791796355)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 4588003))) (.fork (.fork (leaf 40266702889) (leaf 911196409186092210183895384112)) (.fork (leaf 57072417) (leaf 131403384938543))))) :=
  ⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 70926621089889) (leaf 56154801))) (.fork (leaf 44531361898505) (.fork (leaf 443375084243) (leaf 57990033)))) (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 119311307448473) (leaf 4243741))) (.fork (leaf 4211019) (.fork (leaf 127008827564131) (leaf 447939044063)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260199) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 92919001325703) (leaf 67627817787491))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 4292891) (leaf 4424089))) (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (.fork (leaf 96211495673871) (leaf 70927023808609)) (.fork (leaf 457335431929) (leaf 649))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 20 41 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))) (.fork (leaf 4571571) (.fork (leaf 4407755) (leaf 112706183602251)))) (.fork (.fork (leaf 56875785) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 97318390292525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342101) (.fork (leaf 138005018534011) (leaf 68727732084829))) (.fork (leaf 65427854876743) (.fork (leaf 4440501) (leaf 69825364418639)))) (.fork (.fork (leaf 4505991) (.fork (leaf 4260209) (leaf 112707257475149))) (.fork (.fork (leaf 88521357615247) (leaf 1064700371882249584611597336622)) (.fork (leaf 62125695688749) (leaf 128107668906183))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (leaf 53331750412305) (.fork (leaf 58039191) (leaf 4268551)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 4260223) (leaf 118211393151111))) (.fork (.fork (leaf 66528037642313) (leaf 643)) (.fork (leaf 140202699514015) (leaf 53762445))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 4440525) (leaf 69827109511223))) (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (leaf 58384705) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 633))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 4489631))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 31 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (leaf 51129505521691) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (leaf 56515293) (.fork (leaf 4260113) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 70926889590881))))) :=
  ⟨⟨⟨(monoC true 26 7 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629))) (.fork (.fork (leaf 473711993635) (leaf 4243805)) (.fork (leaf 138003542139035) (leaf 62129722695761)))) (.fork (.fork (leaf 56924943) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (leaf 4440547) (.fork (leaf 39729766433) (leaf 4243765)))) (.fork (.fork (leaf 70926084186193) (.fork (leaf 59929625501773) (leaf 466329117457))) (.fork (.fork (leaf 70926889590849) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 52615184480) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 713101823203087120943374598160)) (.fork (leaf 4309325) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 4210995) (leaf 107211444477955))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 140200551768223)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 41206341687) (.fork (leaf 4538759) (leaf 4292977)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 57236277) (leaf 59930162339885))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 689) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96211495673895) (.fork (leaf 66528037642281) (leaf 55794309))) (.fork (leaf 4407735) (.fork (leaf 53332555800657) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 68725987057693) (leaf 38118957065))))) (.fork (.fork (.fork (leaf 99509627953189) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 95119231787051) (.fork (leaf 836910939368709852820780105746) (leaf 139105066770555))) (.fork (.fork (leaf 95115071037477) (leaf 4407763)) (.fork (leaf 124807926014083) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 69825498701911) (leaf 601))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 70926621089857)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 67627146567755) (leaf 119307817394325))) (.fork (.fork (leaf 460020114175) (leaf 69823350956079)) (.fork (leaf 44535523155985) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 96211495673899) (.fork (leaf 69827243663423) (leaf 113812943986823))) (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 35737953542185)))) (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (.fork (leaf 107213323526147) (leaf 4292893)) (.fork (leaf 102815008776219) (leaf 28039358603267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 4260137) (.fork (leaf 4227409) (leaf 58384681)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 57285435) (leaf 4407727))) (.fork (leaf 62125695672337) (.fork (leaf 4325659) (leaf 4309357)))) (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (.fork (leaf 124801751244899) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 96214717030447))) (.fork (leaf 70927023808577) (.fork (leaf 1124119076801887445821395845190) (leaf 128108608430249)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 53926305) (leaf 826977195171021643198180671502))) (.fork (.fork (leaf 139104664330421) (leaf 112707257344075)) (.fork (leaf 48453926946) (leaf 129207851573347))))) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4374827) (leaf 1049843277505555235159850156072))) (.fork (leaf 4571561) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (.fork (leaf 57056031) (leaf 70926889525313)) (.fork (leaf 15940131898786537499) (leaf 18143082831881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 4440533))) (.fork (leaf 69827243728991) (.fork (leaf 66527500754985) (leaf 135805190037703)))) (.fork (.fork (leaf 55614063) (.fork (leaf 53332690051161) (leaf 42682916941))) (.fork (.fork (leaf 53565813) (leaf 4227361)) (.fork (leaf 57465681) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535))) (.fork (leaf 16480603444543774819) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)))) (.fork (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4276601)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (leaf 4571573) (.fork (leaf 623) (leaf 53330676293661)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361))) (.fork (.fork (leaf 4210971) (leaf 4227437)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 70927023349823) (leaf 113811198697607))) (.fork (leaf 444985893593) (.fork (leaf 4489679) (leaf 100617059377319)))) (.fork (.fork (leaf 58203051) (.fork (leaf 4334095) (leaf 457201197817))) (.fork (.fork (leaf 70925010313297) (leaf 69826975162455)) (.fork (leaf 57662313) (leaf 68725718556701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 464852542219))) (.fork (leaf 48051224604) (.fork (leaf 4292907) (leaf 137997233119323)))) (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 4276565))) (.fork (.fork (leaf 140204578660475) (leaf 70926889607261)) (.fork (leaf 117111747322053) (leaf 50601672770))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 911196409186092210184164016208))) (.fork (leaf 57105189) (.fork (leaf 35737416622125) (leaf 68727060930605)))) (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 4325729))) (.fork (.fork (leaf 45636067449) (leaf 69823216672815)) (.fork (leaf 443643552467) (leaf 58022805)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4489725) (leaf 4211071))) (.fork (leaf 127007083520135) (.fork (leaf 53823291506) (leaf 1084509830362490931464203714710)))) (.fork (.fork (leaf 641) (.fork (leaf 128106594902153) (leaf 69827109511271))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 53332555767837) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4374813) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (leaf 464449839883) (.fork (leaf 4325697) (leaf 129207986053219)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (.fork (leaf 56630687948871) (leaf 95117218521101)) (.fork (leaf 631) (leaf 437334549187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 4407711))) (.fork (leaf 76425118900227) (.fork (leaf 18143888236565) (leaf 69826572574823)))) (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 138004481728715) (leaf 105015642808479))) (.fork (.fork (leaf 124801482776611) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 70927023611969) (leaf 655))) (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523)))) (.fork (.fork (leaf 99517816021045) (.fork (leaf 861672762837928402911926845516) (leaf 4522457))) (.fork (.fork (leaf 56908557) (leaf 48856629288)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 4432411)) (.fork (leaf 70926889525345) (leaf 16079778123998781467))))) (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759))) (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)))) (.fork (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 57449295) (leaf 106114751783085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 56531679) (leaf 4309265))) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 615))))) (.fork (.fork (.fork (leaf 4571527) (.fork (leaf 35736342732817) (leaf 4309361))) (.fork (leaf 122606352326811) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005)))) (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 58186665) (leaf 4301323))) (.fork (leaf 127008023044231) (.fork (leaf 54494462076) (leaf 457066963705)))) (.fork (.fork (leaf 668530540958600925356459376646) (.fork (leaf 645) (leaf 70926620696633))) (.fork (.fork (leaf 29140078370853) (leaf 66528440279095)) (.fork (leaf 138005018599603) (leaf 57645927))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 569) (leaf 99509627953173))) (.fork (leaf 4497955) (.fork (leaf 4587977) (leaf 464718308107)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 4210987))) (.fork (.fork (leaf 137997233119347) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55253571) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (leaf 121509793849421) (.fork (leaf 911196408632676376074215096368) (leaf 57088803)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 70926620958785) (leaf 67627146567723))) (.fork (.fork (leaf 56171187) (leaf 4260193)) (.fork (leaf 45501833335) (leaf 443509318355))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 4440573))) (.fork (leaf 61026049810447) (.fork (leaf 69827243532351) (leaf 639)))) (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 4260177))) (.fork (leaf 58384685) (.fork (leaf 51944013910) (leaf 87421443301511)))) (.fork (.fork (leaf 4210999) (.fork (leaf 110512261111943) (leaf 53330676293649))) (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 122608365592731) (leaf 16228362279233740827))))) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 124802288115811) (leaf 445254361817))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 62128917192777) (leaf 4407799)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 96214716899343) (leaf 70927023743073)) (.fork (leaf 55958169) (leaf 4210959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 653) (leaf 53942691))) (.fork (leaf 56628003282983) (.fork (leaf 134705544077493) (leaf 99513654485013)))) (.fork (.fork (leaf 4596271) (.fork (leaf 56892171) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 1049843277800734667185996464168))))) (.fork (.fork (.fork (leaf 58384743) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (leaf 95115071070253) (.fork (leaf 4325755) (leaf 4596271)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 112713566560333) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 112707257376845) (leaf 4210991)) (.fork (leaf 70926889394241) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 34637770743823) (leaf 4473301))) (.fork (.fork (leaf 118211393167559) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (leaf 106114751766697) (.fork (leaf 67626341195803) (leaf 136903762026697)))) (.fork (.fork (leaf 4227357) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 831958574674898568059919368264))) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 24740957888517))) (.fork (.fork (leaf 41877512257) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281))))) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 35737416605713))) (.fork (leaf 119311441764553) (.fork (leaf 4243739) (leaf 56351433)))) (.fork (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 70927023808625) (leaf 55827081)))))) (.fork (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 55024167) (leaf 4309291)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 4473223) (.fork (leaf 53002939) (leaf 4227441))) (.fork (leaf 88521357615255) (.fork (leaf 467805692693) (leaf 66526963769417)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 681) (.fork (leaf 62128917192783) (leaf 4235779))) (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913)))) (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 68725987057741) (leaf 99513654485043))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 4358465)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 66528037642343) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 16512158879041675419)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 4227345) (leaf 124802288148579)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (leaf 70926889590897) (.fork (leaf 4407751) (leaf 55990941)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645))) (.fork (.fork (leaf 4260175) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084186217) (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954))) (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4456873)))) (.fork (.fork (leaf 58384765) (.fork (leaf 70925010083873) (leaf 64328208916533))) (.fork (.fork (leaf 470624609051) (leaf 4276531)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 463107498759) (leaf 4342033))) (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531)))) (.fork (.fork (leaf 138004481400955) (.fork (leaf 4243757) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 41743278143) (leaf 53188935)))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (.fork (leaf 4334095) (leaf 57252663))) (.fork (leaf 901291679798411096616602468428) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111))) (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 125906229502117) (leaf 476665144109))))) (.fork (.fork (.fork (leaf 96210421866511) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 827006209981051255601953849358) (leaf 472235418401)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 4243755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 58384719))) (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 4473299)))) (.fork (.fork (leaf 70926889607277) (.fork (leaf 124808731320451) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))) (.fork (leaf 131404458745903) (.fork (leaf 26941189365801) (leaf 70926084087873)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 1143923699357457876775989264462) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 96210421899279) (.fork (leaf 122610110881991) (leaf 945862961526514563876414799934))) (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 4309323))))) (.fork (.fork (.fork (leaf 56695539) (.fork (leaf 4292929) (leaf 54712833))) (.fork (leaf 137997233135739) (.fork (leaf 4391293) (leaf 100617327796375)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 1025081454921766890906921844766) (leaf 70926620958809))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 4522393) (leaf 931005867666333557035696324664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 140204578824415))) (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 55974555)))) (.fork (.fork (leaf 4260111) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 57809787) (leaf 762606125262424593148619816980)) (.fork (leaf 466060649233) (leaf 133605898084451))))) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 124807791796355)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 4588003))) (.fork (.fork (leaf 40266702889) (leaf 911196409186092210183895384112)) (.fork (leaf 57072417) (leaf 131403384938543)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 70926621089889) (leaf 56154801))) (.fork (leaf 44531361898505) (.fork (leaf 443375084243) (leaf 57990033)))) (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 119311307448473) (leaf 4243741))) (.fork (leaf 4211019) (.fork (leaf 127008827564131) (leaf 447939044063)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260199) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 92919001325703) (leaf 67627817787491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 4292891) (leaf 4424089))) (.fork (leaf 461630923525) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (.fork (leaf 96211495673871) (leaf 70927023808609)) (.fork (leaf 457335431929) (leaf 649))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))) (.fork (leaf 4571571) (.fork (leaf 4407755) (leaf 112706183602251)))) (.fork (.fork (leaf 56875785) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 97318390292525)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (.fork (leaf 138005018534011) (leaf 68727732084829))) (.fork (leaf 65427854876743) (.fork (leaf 4440501) (leaf 69825364418639)))) (.fork (.fork (leaf 4505991) (.fork (leaf 4260209) (leaf 112707257475149))) (.fork (.fork (leaf 88521357615247) (leaf 1064700371882249584611597336622)) (.fork (leaf 62125695688749) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (leaf 53331750412305) (.fork (leaf 58039191) (leaf 4268551)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 4260223) (leaf 118211393151111))) (.fork (.fork (leaf 66528037642313) (leaf 643)) (.fork (leaf 140202699514015) (leaf 53762445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 4440525) (leaf 69827109511223))) (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (leaf 58384705) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 633))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 4489631)))))) (.fork (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (leaf 51129505521691) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (leaf 56515293) (.fork (leaf 4260113) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629))) (.fork (.fork (leaf 473711993635) (leaf 4243805)) (.fork (leaf 138003542139035) (leaf 62129722695761)))) (.fork (.fork (leaf 56924943) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,120129755602808163110929,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,212692057483930019773614647058216423450,198069007849241469819353306711420375069,127596536662731886636,127596536630518583347,8451416384296620163979120695,2520761214370643857659362973193361171407852240965711,8451416384296690532723298385,559878120757257931113495510918467697,212692057335377215059296949878408515700,122368679916897112198,8313575523995877288760840336,3347527697054273456135469600914,36775956627,38386765972,43219194005,45366939798,49125494935,51273240728,51810177177,53420986522,53957922971,54494859420,55568732317,56105668766,56642605215,57179541664,58253414561,59327287458,59864223907,62548906148,64159715493,66307461286,66844397735,68992143528,170744811689,7933077041267435314578821290,1901354979499,1907260625068,127989809984170758318,70363113224314126759650880491696,70363060031578063471875343061176,15624128417435833,15575371702440122,1038482444534174224814269,8451416384314775299976958169,303476245283290184458277086,1761687081187,8204768656978469449680130277,170726461670,147384996071,144700641513,117857095914,2275064072654846713770461000619386356819918759701680376,37971087502987729356439623719227644,121467850038112489725,118260847290719539461,103009051139467647226118,121467608145554379020,1546346762942753162776418475827936876466447,244597424051107799771622916636940865821,4586566354429101257452281882572462297392,252573684006177816238196290913606439217,8153984033592630577723019572,8560440773122258826367439161,281815158975264327168581929053797486906,115702014339276767007035,150606221629,1840079802686,959924146214113622600290624,974875963039274552627521,981369216953220314796355,987862470867166076965189,991109097824138958049606,7356828727185507732824659269435200897831558848760349331784,1906829233628789268760224428599329563179497323753771340,4479511246942883287180971623146208727375,89162127092199144606650601701643293897115918668117,15324652449206617,1797660381532,15320253865824605,37808897559263344393583656522289505,66777521439370740430017735266658,547041454953117720798898323748393315,2463368815891396524965253886115029513221703662145893,1031704150026294503215464,69236481321630906087779769586027,145237709164,1798198038894,1798735696239,311057201673539447808240220712296157553,150605697394,122729011869162672507,567164715057864448183450861143331197,125106960857369153923,1846523040132,1852427899270,1025170976152472486154637,1834710438286,306806014093868873628156406454549713856738529681,212692056859965926832136634949943955858,14273516946293259086010584279528835971925578133,15478992077164952,1028742545615871454319003,1025495918658898573234588,1022249291701925692150173,15223485031092638,14682453367886241,221991379978436481854760193775177634213,8451718616184010128357429671,134473048839004391865198345694923741438059707109802,20743052159596410192788860657480965740592833438237229203042583626418313226604529131858911680856067413647084274479764680577526,281811021314183953288591506789509632503,165333134916631357438408335803191534024847324623743403004409,6099008317469355430265308994217384920014119259963809177078054429390416059142655]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 187231721961888238813671215946409717218600290688088298531369557228163618770493421508786276520293957012988865651032801140432972073847906095205146809779611336077554249258497912704986385536131994693162116135678423609475092333004016594535917372231471511848379999664601755008489977190230268310625935876404809085327818268874379769696595904312601853955988702726029759090100481314196132834754576565055797321651597426530620014547280816095969475178664825305541598313198230158695781262771032948150987553045992679401937545606173206854118990692713902156661767543933644629875667414182690975545040549044622559804831345878058984691711259785868265747815201952408297686372949110601297113065685435267399226488390469695442420442790387802515103455320217184792721103042703768635018154064962436071900241346805516205134406343123887516934382666746180916264836006860028803593780136977539741543009054314877160779892624798149981024066146956765991527773239301712164427379158857016887518789519353409095013550471611436114607633676973585137432580630991771961286313876575293177302524600921549476710602817581871292733984442752255984105371168497422303475570052546157995696006192488879939757265884006312582591557945911117776569108173616460284480891675509350329709852602387820066332050884735614924771928043583748681307046058634694967554347150319609084949417540790000351790238562710185418613399809440218018992513298353488678233953939786039975670442899936441037044475753291460859505115488648597286676087702503243911445895464728177930831343292030315525622970365559868907545510570107892219101660162072666443756349205860998916569302950167854630676257818579667138551215513991638507896199250003445667403429747340198502374348859493064558543397587391682909244339926512857674354617296731004734212436754539536901117634777163001991708676305990981683643818369797495077280390858616234473979070516206178855609552011857064778913534711640284706425794774912531517144294461331019975771850191185329917009000887345492408083470172015798477145483825045642723574546004593373768220858757009691318758921214368340331026885386959387683778662931376268491142020311840203428379015318202275754250064969585052204539898036277045623638771548598511643034860079300276941290389247232580023278274293167305493331743102220197332693909295039463875871733956355112940733764105453146337018902325160868175522049473845561029099945607824739121357351133977583695456152423327725835385846006989177229115581912345546954825590118778618288098021008295320728607434361142760854822811489894259031890030765043993472610673330280114932064539363863536062937607769394807026068181156505267483692020773111269400203935022312808714993345658499948117578489686987152885069908808454468674364090775194477014278384329071880649856784007108841743852084596759416852166778701847713076729907015564506427018359434232984025341523420573804357783195807478138348943191835272697903852112360397876618565926359606021908281437611444971340711910424679434968790396107720317516186030063965861965838290986791629562739952377944891099359190693241673636222172415458512828304992035144052150925826490826767546173912779014732613021650071953394299188574388479461200202595015413441870032575601848979946576782416548985054351199176490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [121467801659600867850,15474204284391980,15421421283807789,15421415378227758,148459786811,90882677945258400215863650415757043863914721474203512487433321524073020,123125328636371276349,160702828759445231709515636518265313858624540599905508033663592,1392042666323261786516983307639042188727824319119021846550457531694795705816369645714891423964707697784864994747814863689856975999697,69235813989854400959545846600427,567185007398778506051506683612304108,124547839937503594411664033564805176739313949391002065381376323825752160359852864755316144597245104758880047855,1363693952990905858950929339494352974330642700723545098573583110,38682367038498999303421315741032926048949011,126764729727234609940,779715480163821961848913371475798953349708419718439396020399081174150419229,38682501290526603175637321275183071092642595,4721985020816235739213540194724495856436,1031664230066418248323901,1544543071196068588884867125147094755274978732817126209,576414187769016089404685779075404615,221997789259465972898250749747359191881,1038455442166899510088525,90882677945258400221852518750129751296983870997466661231228419102053198,3268289863133344097525284803407,730416145139295392617681729139864373028979547398476624,70581075013579181215741166588755,70581075010332554258768285504340,57003381317803621266705598980817587093056845648794,57004139461467950948881932758473788029012697027485,1051739546661867618931617,567179788214572678761046820105851817,147386045354,308408148245346022007996475217786563025118177680956763475036360599354459637294299208469225727372784237214578835594349708346767602478060466,1388900970843117839557519168467276063546966897698362119535718078227166720983414661967943766906559429320657776973146472342961590390980228042065041908929489,3693336544184603603,68798136986615974928171548677079,11403613522520160555147127256179033610058336822223026966941352623214260600067983901487770996014151995157516064995770340331453761454183395,111273192484504558736356,2526400146151145196589419817318234618124323350955976198514168180555926262325404824876508598419152505952471869262379944034242131482176796070911]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 36473513316175961233738747189686487281999441393890316334540595143802638467329661036005997995255003838076368402445896980397893474326247027941078783703220189925172158242498454778413236014493079531062779829609125240499557722725702253389149208022097133427389414641359420133598499946825292594528434028338299213635375592408950420269830034212721427797421886640636815164570781108390946079041208498466165849862334050149379434874504518499435146020146950974383721956621085014324481739781605803336354315331219406844892805410822796351679655448296141640847124809572441861926946496666923528112727607264653600644983157819930981939071236582922604491558827712828811915790270353651320951905063684672712316515394915616686722274536564755829983344290283890524216920303350663171740212380889736549075903084813882405274249362931973187879922027205830175762008703780839445268649987666667451188788671983274269739659337181616487813972883131578353614556433456935270119444402566647871071371888248584362970289241535045723199801017105018244774413283906489623363836675611656645361771126030708261490012375825798572011595532214933017188674325014985810336237721261298979725896834174796001784847702547155491066290253071601486330840770083901185023222537401521883428476138689851866756588919011409424279004723863008454399570888745911901090768938791866828231100714400605383140266780822766878883631936920898530862933432716168588013224096416305997943378073218477128917081851125062576980248545667415281185032249724129641100105851088938059956508877913860349947523698895820352192033966459789127272920651836916629650006229692247082477892495509642732059443608721120223564169068957050964313693288024846139932142203080793000677622179013333041359018793932331298679275334360937766841637908997448217144131983676403955517240048319307370461117174933545402856436376636333042149783187042873868264521224400958022980556053226032790951983793956369833366831380031405040718212799874884479677206305315615422712088410480622141354220605972666901025184477232082776124781037176084148474906051065055712428990184655411571879747657302484416718836772624486266960080341681843911586015720921772915297076372409360529019605430625590069364822877264846509723728864620986973756229430744925273879684667738214474651418155140893569714888323547590556362006208575075842452343250143373450409850550999107547412333564609654659561752684553685870792788124936994409584643997861632265750943371648555395270030325798934479212380612263138758926399468806746428592363129491422762256603542475744873451218651768418506521374025543915417471891552232304261606505400808436998368895403210472468524602821763928948526531650061967393950050875976811872132262192702717130865247657464572232980935892540615581136649967607456431613618955469993988147893294409175157618877239137103121097133301998771085086587609032584015927448390681435923077184021149116315256074735478564840931794)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36707424001001085249352314232383174139286559,4615343940339763719919879951392,1024875792218496114365479,21265856197914095537522028699470039752834773965780128863,148995609696,225985959985051634747715398348646782050,1051739511868956834993254,125106912478857532606,37440999681248359627212899617362448564196555,316886800124171880107262979410813954474671969486,249914984625687904231195323973236331727,21332293111556207734601726883917981499227096578043286736,77466545242665020852533411524153708139746655868116,308768338320569638685837463156680318141639791829,11403613522520160555147127256179033610058336822223026966941364383348323763346367486242991218535016149249118568405892441436331273648969058,126332331384838100345,15570967213479291,576414167304315092601760240004044163,20696920477088764823875642367867344109343609342537905863012766305344601329980720759710077554333922017400414741370495801302117071429017490944005621,1067903541857171333410576760456522562663498795876777431758915157511173057641110475945009641829398042145551691224575]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4540226552613290079380192290077092468605429966161215274030854725229753267007558315545701288908785033137941446216167236245391850567109423133749496243550651069275398710655386442351322630551347328068344759693861934261594789223180340599118674380586430107834964713045160167513282543366668415326700865695893565931408917564881297983091518120813226466958115175640531033236692056714200371130823083002238527897552635047812727320532988573121668897502125347623455768432380275003756838719476514696766131621308958563601316107798492177396494470912998310338721430822137244472292237048335977625081442023101189072916918805625394492803867898084930785351394716060400492858152136963765741531474182705822353833091784174255747958358652537820859013219776627062338350671661913686250795232108826532246203845509024770253259691774583203459136824572308541316111713250195108327923444235181366898849940213692565385964606408983058695018723137938752144125454010049108182654479924549818346739257703327454783677777291324744043432639037163163105369965649090430062707579874431624668245692979283005872695475542623229859484855143372172133250996634022805444789649120351103409809478555490790834877771299216621776140631852391602519324376156811205192551631398529735570962127665394096491685313925997844106168550174420970233746450880211904049038800073779907020769458750620693002207075363329896213821060377873025225525521241402441893036498338937284080972686878454175981766969481246805560849295303952523203422320425642001705360985259895821784626601335481715128827374413313738608612090455945421127753889298085545182597852452327959843716416689820677406379361199355158102073029615707895554135432345140682635184711561804527637623194721967539551069886547029695321465559274490339324562750713048546919532655834481028731994369985744581003967295315293885149377710817419778242399928938882712502475615678209494634392856116603530832162482204337559809393495310728191889835675204517917027464920328468864108367663310845023339933932137024176449528428229869798554120238771760688280901359551724146345192160774491847472141952042257723978360094696433854376662063654507281465067538364406932002140184771164665011332217933472356869777669964240113184661566472500870302130795309609108489199681343402582596976729632833952141761648387292442173124678003662117932672788413010259906496227358122540755455903024069200273493614527775965591259876033816037634756007341119556312717102926709137093471969805528892343070041507916237427242013315237295608582628080453124951359885938169237140355797165473762846321038874486320889589829536635434747439386575961021239325658489550248764365285803228946158441188932202268655157284238575407992763831602600720593002997670530574521791984028194365618775268061414145058205381140791908285586643681055758575312019513364343001362668340501)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [17228848493038744660099527828258672720603938039553456474163299961731651162,605596502395342859349655892801334785621373491425577478751914563173,229579516026061895519168188801417394868982202234223313043908351033483956899155536776827984049018494,8536047980341835442569942657,69927305056879083593766737876611,156517474458303209121830243986759581312872513083220066260217737759836896073509,199394179373058743697148950166381139751,212692057474055513679038393552328464217,233962301555045857633859777429498763099,308408148245346022007996475217749835690015693642763880834173654098921183355039774114185114504522511598801020921007811354952333911186839457,36707427988685072604099932943804354980321191,148458739624,114098476969,1393964740100260887103775631151765384992688,69927305056287634861903425378226,302758918641572932101807937937879040707545634742,730416145005420137376698494945947303714536061382432695,128267647849109737891848533754132183424550251919176569642869283925792169946589538641291715293889425954746505174,311059716959742275538589418610991175640,15814509490020366214919100713110651720945556192251450684359119867642240225537730210584703420528571957647353,16088551097671260471640898775230683196189329374307815811830233772285710617613618694125389562976255]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 71856319852521918736321006851175507289882370863759524758124763874230696443416796312885269706690794339146440066506588922643784615591566615458008482452355129188482747185785691038575145098047684484822962012464600525935329067409475518413152657847310706670166653131289504216972085540669783128640354935432026132804726156354658333679436269387474613846302845648395028240030174935096112129586500708908998601070498321050910626087705324307786388122352527230295294516193246954315178930459985924391438418523834350822794716464597751721268129582002719334992448926097321054077864216485577162059894383301620585836873563546227377452837435227121185391824731703752533485990586105483440668150078494156406064433322264651008180964426030063778930603205260391372070493854896554755537498234708609966948957052205508623725017462578422774623710992000741001617140073431422360689126183119615304735699951987400866996860483064967061787098008427718014566061856967773637003821893095698823467770491536504846668776995964875948612408272990087049682574956876846450522751026311091486675432782672632350034249383813689504500672075195926739819216103689081594167422297566540681835380090593703577797674248068621622666595885784193248777037268066824138226566540500290981777549739773563964900122044641288300934853512936249716850818653588527253333263265600902798578489509455702751812655351612177154456190533578347563558488308667106176241376508348322373200757752790771072816318399975216640021164383173229043744221471044761117550872569992584571687760268390630077667232961995959806318015933083058674714229544605286535265202001170952693424356179118045975036569581296368740383553897645801170707623183434429956647306532705934915559251023374507714318986456085151288892998616867105853395356836200472511727346965173393556443069851501218665040033623424661453817448747875225324702408071417200223426854084858473617673962762211686130585084244861773218857849713822141926929547603684024317943334975685063412788436113226195204895219935846460491783748318326657003009831572036980042249865763478486996850249926865721175745724517371352382213844525380709980858445808183511377754718599568512666556492731427190376529112174831801479823731192382828470122494391845187394131697736300566208605367343177011921538759979207986017101966835182724876217638577388556086617614107483502747204802203707373112557041251205825399527076317705328312071482253227495491119253961115463786813793487502530408419728962774277123542934216223084002659318693827065534789212849767294339827814740745688770644651071183993447707209868563073722089182817637291044499256716784060471432948559525840396391041146633971625006434275363634307494174999778090103468620453629226195914114150049206633889393106149850215203736927264756244954497487928028817905093646870266310880719552258247680)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [122296565148254541868,302758885974465707691715445453916727257797335188,127160945490525001879,572681748346290966598018158214355102,69451935860136988395560926025890,92402905311148209546573708741826326449033296810931853408349166238439604,127161046494980151478,4691412762077711676392349616762386487480,572682221906717748407041344568137914,52651892224829661913255647606982904977401431374928525060351162248850923223284717764,128267646055545418014707538995268690322893210931606942307133808623378727368813190197116540141803740811759819083,1051739115552189626390860,19106137018835841374093450089814957481981597291529527247286631573940705614,8615850366254026133736364367,93418401976485156176959316883157276396726538517406517817386094474804997796702574590787928572253323853375188685028844163320714634475478292818,125143235944992741794,5880420403602183969416575076699712502099283314270780949695044716392281984365663606940990326043254723501266883197443789625094335428329201462231648252796279484891650867698175]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 174453269051709322036625360358418579916580238007364583982059897472686761407090086975786300593808005919049881882737146415560207570600383967213854883217185224541671519466426704812386629050290581086826892353063448899726187657577273588437162193553916256344936832176198508982060417424296477325344681649927447863409495625105060730654269514702465776989973359502073534095810428857373891335898506005502182223806733167334627492167140437727846584617841153360078473630747565136625394577815433375265092380840830970137487294520968865742077055884636343565541860418311962184961093720631840288551272975185432093985767844382308517024860551408464948890902338822765843740450178543626768718727928617777708445050554251137666971792155372224976028179836135979735792808700315981608318379721659843630796996623680096220156709017050698754878107507009930353134902550669485260655876518363560891375037472508554146869609857651909498056097400023729639319785924864378538765721067526935379962186888499653628080095415234912342599413512136461616530272425181448999584080906994324653742545123766538999842235349543523436744385056966500839697506674065438966268705535634016815806433145791956031372535490471942433688838717758516667644086566708014288171125243288053308746985694469769810167702870709036759715384118676262280747812939256942155578218198986030789814226370650115159815701298935283054350800309832593474730404292295833307283145436616575451760401086336082043617786282938895738713020434254602312264656660914723157892357228118454858252455832523122544372456715719837840602823817431553166724472111961033875193527017065087089379759977651238099308404100176231596161371845719786023541075842317009412357863849257508393222322769265300074631216752076914242302169201812585168851724926593977894799886868380555758191631082454117079885578498277702326240054803485560354264622943309999041766931774081881988003713088380301795396608396299709942443717589570993316006479740443649632264137955850946435069925008157658240239508510597036212626859558340003176881805016753553704546853126938422906138543224331031828382930045202813185299159313375380517094753436941538047131055629061177963851774921756274328822550191770117789572988573344698933597457992901976737861291899161091958718730372899253664666131405742231235749174774078137429375045219589795193101338627846308314902361291376383267905000400506720390394194114114276008513102576837526179456236107056345159787720352625967631055120356844703809331388345671984772516983916199180698964567278132105717295837993336561725131597326204685243661538234329135375367577283517811313307087337161516731000015680067101653106731432864217134167344932194313313395631915570287573196526325134791989426166571771122852940506721362459526616518250337338627999201292748719228)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [174209887987024578564945334663267998338742528818226127804960,8398524109233535368553404961,8345329897430965788102203938,8015285767888661174575798819,126372767029025151524,8371927150906203168004217381,8121673306050084797419723302,8148270264377416997968910887,1392042666323261786516983270911707086243786126236380983843959086175417423617772840674298538708686799973471948993730529433257645283969,305740289611161949215212099532488088195,287925457635934202927009671628011524923245113645729,38682441475266792854423040603865357403101882,4692738435204877347167925724912043530944,1051738754028333201693386,128386126751916301005,70580990671228353688033663228623,578199019349436439635096395136178904,4692738435204877347167925724912848837337,8775354693970262656056729704309161585383432815853088163696184876890108328428951156328024328227355523710641655721597769,1273775605519941055262925589128159875547158103128749853085948451665,8451413137669663191098039122,303082807403047359047644272564933761875,25964029729518259674449466625104724,124299549525,2003742097826675105400984320001599952296790,3544834860879480665244614615528427002604549331538463215321358198872838267004733758922136437,11503453819813587651416110800063825804966090418271508534609748171657,2003742097826665201880670036961599782558602,773569881956092336944286891357319727827424933435789423897206761256670419291596930494544265357634473931224518326786179538746775148120140630260848981189627665737522175]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 576045088994191670159691524288395231348294154356958461144314663892702895808445481313795051206743885264738913687686129841249999494395046518353833082965125697820957097115192536030451190606243644163371314909608016694980117503777217332351153471697424696611438391214469114150561578154089321389797800335141309191612995492031010025480773893825092981790967127245813678279501619261630419269705348643567141413176169519235101425278416671020119038261627934644592775593828930799239483120800601475020218496677730654685203677801988642529822675170078788696136057563657672344889085519699062357027453984242225974141129177520673622407472919627036401447015771280402343644478217804948968986269614672013165175080748594440376978479135166024578844341495795658838598607971307175508453701582350982919341655695421390016808309622442194792907011638940520497420627394863162344618215205322462641252602910709588708312785046588024060023891565848544273982172249345117874385625573181096644055483129868746301584554054215430833188605835990792688618867452184555292941563227141383524993777253065717629010140553798690231331582014552671035359928384433378494309419379621134496953711927419351351641451428030949685316956939302306746815795765304796320436296785197301822426173634222376862908633562101163290659523857681836441073711580959196653334892543594445792300820961462721903378554528032550716070728991420648901218929663273337530479143944240550479117516573409048676814843542936349290430090992630980367960610061944945176598392028883179967413698639377825664374384871053551221606755365131054303319917969020077849471103150853853423030091200280732581341497772895443482150770834766885549945388633518205648735997063755171706306221615014236501274731080385007925017533745333139127882715107494022385930750701745105532788172096055251171560321312444154468318094016377676576940822208079401035986996265039277380456332739853063530613714475357847864526501139470422188251240900382361380789665872621354305208931651911851501022342180167181764949572501985911481433982852232974964523310456364130789618206147249629842555475283674156558652516753716893528930656721204285216150992143804385663815630396306680595067645155935156056291832157081689147916553177719690961314111547690661421159664412448261633163885175336616856769548665069460575436611312383080392670834415060473871348896905040226033106667805312800679941511337340661129640284052797383842617780837629998780941357591837655705643381284030944461309818698030146086690284269550214895781436070498572853729179518613535257621017083579386754268214958457452102607398273117387516870261858359213811656597385558133161871722282859976972173764343040257737443813303974391507609552098940294300294778203761270725723219588287844069300093123280441794074937361810189933881838820299574863076073613126414931086848369543833288381642844449770374910346389940901740971830505246672)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1458260478077286005385437383645790765856017116456630395412961120397193192381223739005579136493830302943386788893799299335194540574651577588996101445426224,15527370857258034,2554350682866120707906098876110803011554641745910847,11352499458724360814285584859120875645201453716563077689091180796999,121503834854666345545,126764681347112180810,123918058929422539852,69233814506534471240789254839383,2003742097826665201880670036959400759303258,567163407788337223271637043863460978,8451413137669733559842217075,113930910665044422204533,127161042247548443767,2603972876948478525307845899362831593364893601701004,3194457385946121152226471856358437451620142162682430236674478782427104347214754168371021716638,4736606528769869814110629977566932475046,323753438766850386352352519788520380429575084629141956132112250931637450264734136649573193390350629298096785301148265350993443261021003000,51807031717475622080082216973309396484971557208981192384951103878332251106810371377,93196913753013488278414578310468829471341650563949254715606836716306340455690340122294580674173271316515979347993176376981657543508936679399206505246992019594652,21134786880650935039002515025175547629166671834752392608,744509495925518454805422013836553542948132640152190003362738503566636457382,2123499560992921248754203792079579743722920,835980598845191446795014043157334446257994373655829104076574858669,286468594613463050366164832001348051790752367254959,252669467918011649861278702450085582709578535908145352226315159090942647923967919062425010,285804384960600707011213509683399040436,15303791968375712168966197352264856873866289503119736693520527990609477544662927915092804805874362618060218,1874153607507766584546186224200488913069585431222381668575868007570922464378467782265399650996386373058,6546229638786262776095657990230062198940501482081349299139595658993478149244051899410909537189906296570199321998124865291643737392467023558295087786354348692996255489507,3409065600954501785521658461080333225584310356997169967785840200765705193936177773867539952,6254368928884991032419078888288926453854702041787009760240729862552355185920669798497093998505765478182560152900077107886357160657226493104127290898209795896654075895295]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 837389997668829115711820020805318523985384767871297082762390022598886923024414851645972750522794842420321685992973729888918503028811247985574609945307961937341806150190572646849279452008379622077893201491447686757440446905068990045522859035502389502030495860127499910214242940828710741682160960090085892689878578428876750680868909629140144117175007516102130230021741670446303412951048471356635792658463155548969624917863169938292245022130393818337650730049940460194679906291313174656613676199120581130831969255736125645555713097298333571979644265362002625465401565707660190654435617692753847536697521165667646037157738103507848804146585771832326795519042522432155653241307637433981090225865885904725800065145984968091552926956465284442468619399663209950581090319574492329158398814745189311439037757276460288730815968586773215036559872049587554959690572318917650238927681303626103305600806081825014051813383274660050938266722109523146831856529140192139869428448815463699657882828869462594462226357816423227006461584954050656831809397594915262024947750735164817050005438161138241824016994431779804189139913254790328869826803132128000799251902749551073003152433832009303295468826559200415734190848770472880561841012296311291772226537318248185039580834772664119110094952107201912867650667759634837385080794291021066776588609484348725301112463733445587631898989643353215443474700672577792540664699947498170124879967523621122445120465027324377985445640165749184774403115351015649456156408477803532483923156862695645248987298693871886690755470908162758506999816240715042542625068973284303395443796887706192609880110328774318970294807348918734816871069506919649965279740184439050491039171545751169148812945514985483956284858776261346093686673252251981050900608029856769308802545604645033765692434265656596701385214546899374735989872066296467385133349929126097861493634029731117989018317220064834406694960580284434032419703483072253571216735952134032672822834961643926403752784577313713704452222704176443422155862872880262039674008849068143667055813500178493395507469931366638775957354885972023063206859021423954752258633498032305115628526884424114638346286082456487324721385417895419751241859424231790827611162805309484474767735386978729722657311874438472531656369808684367462751364984159869249990814802278824718722154563934615428893560243779881611537454675936416588845966293464328498145423757138984773544647379047681407931851630268288262698860580825807196277988748613250971119789373818760498799940340288252271334020943140863134061994764902267092654867821450726129242186300164597395791262670608756416920716685937971079621447162000844186835921820551104118841593948367830286272198024531232489752892647780885707628133281849119380116860066501383116765685925293182617963571566829597116500050094895839819022428046215519937453236590477838144)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1890257978534817218317646059142045728856201493297653583367823208672185734239241247137691376630780088260021095835638539203900316436727970543099564938268064937451668274291604522303249809838022475,2526479550425874612289507124983806653972608562321521711793550574382886235876442942494670719447320374124817475921759271344051960538663535878049,6566512431129185668015659734846667533958723622578326981518326964508818067216420363876332318411353369661911602118839340344684167626950102516994937326732134436807928618997,125935869479409950712,28485268076459328138102267642979177751886417416704587553901700753431607582086076911564443000831]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 24478000400507218236953629110103951193621231858161874975937228519270580939450482541916178791589041472408484550213107467446792656464233610213703548964020439961194729485925277533519200606612616309398137486449564453774491849129259329380444445883512098435696704027280290936476107606808306799622170691273163787057445177274382904443602301854502875328723030028211051962176553934460953698182811288660160584513689515160020965399131731855633147874051922590417187437645155179803411212579174538901696470427859045380792496096800332147529331984215999400835997580594716821413087532154487067845231285898238605956753814596319902071346335016079598982284378471565237541201804278227940299983787424526367476918189061421429596834929776995821165486112262969000234064327583050125945237996414080388696403007297368906309776389734333679737344565016160800426565225876756564006005575262833213052788859059286909645107248330633135716744355105325686945945876112371529161086106752815342974996472841013566151981316991179504145900580568505773740459407366637005277143015080237384145999936757636296504254400533498874911077439621659674939182487347479288946102370793998383538083496810403638777820186412074331992426478479660585663473221283145109453928686706159332310820404321509578065814558736322789946701041056924200118132371701999670304152925090690995788998346006095422098404983798962322045675978550718308364992975535877995407449641676506926322622130701753844055848295889966315572554849635246197596895833674587114593179058138853831024634732366709832105414301520237475021718031160785221068819146160178529156524004097947582534611242485999898910147045474777059270041812891704891248470708841674733757097105387058382468056461630674845391161273454274477303501497354738957352678771052209832785250289137021173135070332593331176881775719055732834397921464432970254021718185972419703868104340257456583900516261897626458592495974278038526093075804116757846948362876458472135628984711482206967334153560924015948133499987468884829750884987005509608237407438458442536273818813337184790306114929831633667317988893806544269741416718323487052481181902654818862917534998464888347327605821888777016924575547771965138070675824350868651475057219704188082673462936393873007531641391295990138482679157776887161493034752401180622320600161395939745105595508466975977070489567723510628212275739578951824561325736234290572130946749713652680301674727795548053211411960017067771464600849914380082064168152339085272066858184942217368664856672847232348251518261556509684753279361855509492148580663412421656328288387661201590169721794760839400625796549364862619355072717949115247858177455605482348052365377846657516196490750489875241850203016407998077410986656066842269451545)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [169927083291413792299436434437464243926243423612839475566889536886645425154614672534934525327378879541651322456983027268603453601,69235813985132034476676201390243,1633471677432760747863032226971774265729188,20402610344,6964473950859601505608801407521836975042531558625231904938,174755438230887978426080964625106250420276018610168987525294,60202529675258876331742744817639599,212692056859963508242591602950808805552,1870148247772,41945271053836209382297112546189534,6211981627140975806319487361873890217201846840434617893687248784530447585152929790164851760730992386020927795291019208291301853257321533797472324552671987220419778289911,69235813985132070505473220354431,1458260453103297602857499523790143448494179789446680908627897538305850508597184269709490185030281367505319301750918643966465516067480221643144519225549207,177435909915793841925352889811398791354156503213717522343154859035887020355048615626966189990034845777484365097501764532287706188114748272213852529054,8286979155640056689717420454,572681313278153189179692227813810603,3409065552429279364661085812533593396023451437111610953986517747622136548572006709400281518,69907439983678096490954147078576,15271857637138866,127957468826480992336143928830107358010958148405071506229830074,2763679237010180272517210893883598426156536563327466778958738292318665,15554643379499642535840338029790255308462499222350157498867139784940714865783973776718685700177394596422106,419722106867103040512633171628842339549734071743663459987296317173296630244722765821884638447966708010818820293216102018702009642377761674623219583252574669300435212713681068528,21227674975944577833716510507102956397601551389015904745471674296623905189206763365783683358663165,25963385914864098084067847676371455]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 231560897873272977804409379840096782151173037453995432158093127938578074987362048148879809003914867206728196282124389368127177545645203074842464392953043701772086959979312814603768289054984196789723195886638005681590731935290783106291817450498864132341098171017779900503392215721587097537670499613588309584884130130213840366654488776407591095729056575166082551512871412759665179425282509151835255128519099914573941682269829216890034410498087066402951933217973483523195122685743479532122738350393696719922891223300834609230094769880251787378957429886013262549358092942786295452723770976504371122124858828767246457504994394734503491438798808780671770242414553399538969209990247666369095894785955801217729826318129452781190961129838043591017288375458978475310339395732899719448229977737890653959108613570509182392632322242454310959838759176891359677494297538761895646973579936039285639736312824044339172684107903330624078288958102947912917081787215586460796957868743498141375881427220033254893048135444633974664167117280462227795335084011223454215693237757412955274139570118711387896089844635377969145067241066446770263505496600565126253025225289588414325082419735818867893562759777599465598531370230220331680681234784997275543369931792001667988010460498059418296288950910477072270632664021758875044667508408346220283795797828736427824048382135422614125946935200711938873321008919704982808007900155704699587946961097692473119032679106427460779655659774271315996446080750538189474637204132839686023184764328701479911621516575021774239179475334703856302816106911233679985623623209734609917191365975743649246069439251762404011696969559247978272958097442309942580909476678231995533380474255241599293053228371376100077763122979763257905979553857053928631635259465167848617016767907561676479276781361886748313700783499360864944176965076083917238163954071738557296137182514626359390221798762713012473841088193029389119653120036532684283772668447499272054223617374639187708506031717660664376053687871263169555135040219489904395678311495946265358646687078784410804654170809717920412046754390158254764821821775058626199596808585256996438571604159570391985399058106688635043150915838020411586310072785272042481248270288837050131326364511727544968891527698206476481887774527908829748246180174768520371891506801270350450502604010425734356375906771909796497817445610657164436231035310850502155063635653726702391170999771825226410623216817701712345567522739657650894206419932032884151166160123820328252070449519873434821114701935333406004707446808816766484641244630280394313486874986923719789221392132391615871311372121516483366757875404341598245109060754258169318922343282410259782593843944279210277323177719816311586067339886899542057239275513551717707863411399843272174068397586427521313942174359067689212)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [169524198559908633499338209499751128679298062373236462433939529528910661177047668673563279861434504421214389848604836297304354822396874952493217457044,3268289863133308068728265843614,314063493836503466998687908588963554272194922085261287000927744514011036089648970407208670067432859457305737122098295941479739133631862236439328403955140909646922980229742794804277758199044485178532304105719213357113603841434623]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 112826485196655868453262245918907197279944911437953157037522714219670630162738564352085501055765607252863003261672823079287498961136619022120290526971831396313968405790407111349458878925646561707613821650067112953634488357588095984848744001369349406742554600596992367971862008902964757736481469657201612370965408741887181451977895697191531525132554025650564262131263733487529909385133277435124735935803220443905833307027785780024854662383361580590748478411777036466386913124352469045075479145105580744616824367898763372335814028860831879342257607265272552623285595143510712688638568719849371822841238525711105967099000730381638423374526532245587759566019578036539420175863363570710276689092338448328022760726427286143434109053442915948359883611155649738690183943977676342521567994159174517048600480158354261509911356962324345884191746356397667903798460246542074232022792738892222384122523214825408642163709393909658957149633486544099163836298786494879673421175601352241164104587607612913188570394046019311920251580285864749685756859674860556060980314503066637144588563063739462341107644590888563554143560237381875715259620455763733938630789565956668115213453305072636276418944832403463202660993045474053861013779426475103944047191897363502453829342062125563441541471763081780827792858161917578088373543943160227578550987735776493566119647000806383364993637208589917104692219327192304217066112949475544237424435740620151880374877980875830412544972678809521803527234212138836801448215084895353173012691598153716863743287160629278782574373725358326845261215509387033031867792787623487613024663123059905579215195694739043357779711988745250416860729997931563476748124215243122352718870431139139099150238231010300527230827059368365637865681084713188082927056502097931714354731218663977547998095100845082921303166394274586551972195866322427856431739316634444216775199124903171322679539119249402161909259758027985677097120589320230414140346343386517954131371765166394581413510611312841474589535386661240644012103499405272714237785025125307404429558956926337446516548038784218850396312303842688505944722457735988085773233393635984779730589630892195925048390770411368973400512245484979764298395531632272145518976288811801995054159789349875782520179998920886390241868950473615145657627690063861400944043576859770195699237389059784159417245251986537511549500812103838597785853761250133070475183989904697154648393902535250163911925588070264933514834783416629525182234115311759397772732809911076332576026745441938433149329634201876084223762119713605633746466165899402598100080570868343519130434264849198572737133272978053693192466070802065118994604784882621816348740554128537340040024068871225969278377209430019324)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [70581075010332608579074835457062,37641933694467473947428850400360941822096995978726245069265948233690989115453037750882130849469683375518697965453140788412744548328696,15623750214067451,145237976325,120674974606304748807,69235813991036703948119510983948,303082726124846467286565897874597750029,170730661134,140939797791,4736615763168766612058005986942802568487,4692738435204877347167925724912848839976,578199039156478248738720929056662828,14730843690870102,212692057474045842272445421333364352468,1430068791027460316735567237804716858494752630945102250487586181001055880632161932609572307345248428035684471189767036818229541671649773009215109837465057,69235818830280045900932190643686,52822338345608101712683889631994395755894570111667854432189446414417938768134841845,4498835354208430807667409790066030093823]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 15337532773318538602163865950623841179185194988483307446108481023413032304060625532054422790906002088786267461001390477179742240138399318504002791901785794903749555403129069598150054955829307801536210424739149195614206160392573035831916567172886333990401820435555449932874366063606731477103290089472208896623474216473544606482778894445205499434574155444277478946609311584538062668548519917613579075686013414908618670954492232975391417717170716897939948315937199144413462335247577690740702741378819088514454511396778570813062683866810593037610705918291700861302020746776298903520902083264525424995697368592866053299192735380858589749265724905144975798641650292666495537088058811802780566649153470652461879723332948108388504365168164197561528284689867232818211908179392519001711329924695681293396899239346607695075838705884720328536692008798688362338011139494026734367936034869568707588226493244073617338738827291045283229577285617211382945795680280017092937740549778585585459312098721197980971289793959468677475947887270738068324905582364667712203915548411360987846256526724105417636047152523988870853997402265839672488734629489916681242875352513804238468719447865413630906894193293094272949378987835303748691585704083395199423730005932615775153811338867396018840431527624458057692232016855594376865173012057354926189792725227625792200546034450979321272469048931366367211858527542857713725058710540132943413567929119665492427485668982229771290574892243229202245508173954506247848656812884963389774953762385714035897538552008899845663181961191931881681957059609963098320483695050060466955444736997204088328824027906204419748319631136834402113351500564410498923364519373774268242071281529143368076188186517739474529506122097285142438475629640037389418814345819207829867502920895488820372790516070969870997220811121954164642606755149784988417891534577944119230258565378058036111108753210581771809510213915585656895620600254886830048646984757995032221334408972379659360646805378648854451787806854065334276425905672855495144295017343541578710566864161566612828046824455265614231994444225571753180421023055640007346026157956520185362463198461148508659385856796170713905143934942304370864513872995863376311918005657427218371077837123924280545766331118814183740822538388021460377518888411001442630502547399762165286689376794366655021796242065798777228701382868106617135765075144207824584811954191024111328475250138395067040170841468043053624949581306199495042785564217718022960203775125291149030844009105772960465088307030996913738514842369655629760860241439287445475699601753773768814127478311460772827444442923810978886531720510066337392104686625532660773948045396966928079402302069194845556502493134623417753215204903602867729978095639020875018698443626459049744060030729809536216463134250907014460232894175172649735885716397126468501)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [43893531317140859200334999466354244,4736713942984869075854294350433337353797,1392042666323261786517434337902868332231011656713554779035839366466213148684682190136543051552991271124179860292042590560858667066950,25962682735907564155162430087800395,46710269516,1038482426519775446148694,244597423575720690355786573903256004184,1798197323357,1845984667254,1845986109048,1857798710905,140938356346,42269611266746657269405941041079932,2852329912262680086762054231682,271180036934751020713509114522490381956,30506011840789485154589468643829386,64987088914678026340640730752654,8451637450077511537241466514,25151445798269497118827035401332375,128386078372599277211,4337971620718603565688125335227,123918058931033351872,303467979844908465599129285,69235813991036703948121926903494,38682441475266792854423040459743572257482440,2931588308253025844315112646346,27585869709377320450984302746445517,30506536735829361033118351235917518,25962603507745049944881226211829456,34400759437766595860423767918651089,244597424051106592026448963721682659026,24015403004543931401038843736172243,25962752096817538778953089885316821,25962742118342495460176383590803158,3307908780684086572792720860889,3307908780684086572792722695898,4674761435005335321266385856220,3723878398533908756920509671134,4516285765982939033117443499743,4516266421989107470946063886048,3723878398533872701730916673249,4338039321449963725853593118434,4338039320564501984921908881123,4575694797429831507103957067492,3367337155829644687171580995301,1810548303591,1834173507304,1869611312873,1881960851178,1894310389483,44947780779418154409083135273936620,44461240662433752828473741698606829,44461379309302662587322272380757742,45434994447018386152554990564091631,44461557650050641426996599906445040,42837340469862738669863241236424433,42512821916204311943080085215848178,4736716620114328340358944851130610755315,342953480047288922475410613373931759348,42513000181990477314493308056512246,42837697076396882880950791602775799,38803245693227757678421519636638503999547128,2918428407213271075427887035313955492243193,345619643711124345193138047587182388986,44218049870799285927118155486930684,139865794304,139866056449,139866318594,346276550036751212157670131024632620804,42269433000960491897992718200416006,42269690494910352269497032258496264,138791331593,41944914447302065171209562179839755,343625801717446971383782336996761872141,145240073998,43893095480028267547037878207063824,43893333193531506056603218662598418,45515688248320401180953658309945108,45516143836856244449458620665046806,142549755671,144159581976,356910374003030539140900587506875377434,43567685481380364176538565123385116,44542132587345121000604190248216350,44866651141003547727387346268792608,140940977953,42594209048568778996280188279072547,142014457636,142013212453,42918648374063510722972253082232615,125503519517135873833,125539552712201348907,126296249811261007661,126332283006326482734,69235813992955435547764557424433,8615846824533484254498006834,123125280256248850228,36843219267795729181776880734129774940727096,554523564621892117937061686239766330,124710789224084612925,125539504332078917439,4586521565243464228630873813984763258690,125503519518209746755,125539552713275221828,4601143073207005451210001295472451397447,4586521565253371375722615702271308932938,127125013299914680140,127989761602974459725,8533633080181671171888523087,119053577583770806097,119089610778836281171,66314175143901789397270967461718,120711007801370224473,120674974607915558747,4453598765664926688139461968050586986333,298786750894781312776087301023970678516867606369,3049092192575986951805936803254530429003619,2967424424514961720574726897470906058254182,2880264941901751981802673360409854716847977,34401264526975211570229864595400555,34401264526975211516177872167642989,34401264523347696187571036261459822,34400789154372610601545474997757808,25962128096456232452716146101069682,25962752021863695240988312292730740,25962752021863695186934120842274678,25962752021862809743218582783797112,28234342353514140914939070883145594,26773998937976215624573411356125051,40729594281769365617581106337097597,220661827365028850651958753277446891391,348271771372936963457483504523099318145,346278578495595070196581451335937369988,343619473387689757902320179812118112135,343620122504025238450773837215376680842,372868818605234967033006693439099185037,356911753345538916631358250414921557904,348937034487164901942389065456498059155,351594841362399253139743022173800179606,4516284557057119418480484132760,212681753306747125441132805437084673947,730416145139295399929084812394907570286338637953083293,1051739150345100409546656,7991961705168306560635381665,528804409456555926211287964400592802,1916619174014397305037376285734136311556006,576495772311708179106422151288792999,69691375927705657841269740218280,8207183557138646914501289897,4391781955832163595749869744951503464365,1807661689774316348168214275873845123884976,233962301515400343419901837545875285940,1051738321682768973375420,69451851455214804730135746553791,8615833542823685997053454281,8615847119681389467405232078,244597423605440923148112684264401119184,308643179329031394618292318006298218475689191377,8534839054684247048303486935,4736713131391332170481079675160967391192,536331471165347983835383557687191514,8533626586927744031986624475,985574056089770304439594369315493324269537,308362720825077546577337144433982837409543173312254746675623387098568353810501139291228340485249740608105429786219949580966347053662840812,8163058316718297840106513367656345928785995763,70580908382810644895949970024438,1048517509072986083403767,212686864563100137711684613937781188600,8425041082045989695397931001,565394975812547989158280073147688956,281815159004983351772886099363722733565,8424816769656296485252343806,568949567110239349576035035673372671]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15813958557466456835669419226236042515864127030604090457479491647482844825613619557681190116088121086871142396386912986315497278177211772949130364489779152800736313350092180993030939051492070071405239913945301947676238744716135663161593501095983838059832681861237854134826827485010253123627924300230971812233756176145832496449626597308419684216068466821051904155051151086528042574314732532158553502841075230154486081836752313879564347514285452626034206770977937954020313020202889266349996397408769458192601717915672252449775920294757866368069558463953754168427964001878816563884170220550928278069935048271441992789144074915311007661472150557352882127330041393544098877034799796786493589134957118148744669789272603345408377623182843922039503266581609261512737916444586008501670014420648056527690810424821074983327650380821827442982591060159944062841440292844050151074859330056245265409059150223169477563608281589794813010812450830070879188401947996561094825233575655978525866185598790045919701528133289506270332494663533820903482198496754969991896347446645564269076173238582001284748972156124408412144930741345518861285838918798865162844808659140864795133187142966542634174851511211625451518418643444126260654350080675593329274088958630347957951745982964548585633892449964536475173289079433079416611627986171594889195109640910033566804878541416869051361622852563768966675083459241187657634263496235433762212653671658672046109689296115322585954933851400220624918354304866869091309797031120237407367473412541873344320310371549475723893077813901817457321491867519859482224621959664595367948077711270644501562709230659842222073816344861126009949741294130483945941778536544744666227406633127101457019517148866980271109183609129399509905899956763108974000930412098180171342465196589464456945945253081210209028028073651890694843601011652170227986414880162706385762918811998267044309224317571652660009293886609936492269538539513273287051966115421218223003041424448568480233769969658590197176823803574528531077729865370077006121533234685972783196685202142416201786652910664580559074668357843972179968816743584425611470377046273919162408171125382625325415438714426569087294515782169309285173530961373155440058053558659830749024596767648634903430473438789370244117419642411443511648886080509503145315978042549538453387518405606594355998990449207038109750953253317852420742992914417720354582047002042028538946833281569663700233854534168567739451934462372269483891467667287459988575457533182095286631914576362731165085143051611717687163089512640075432547167494241465446009468125018488257436202407797667906526494991583875001412165808716605793128493383605079027459390064152159124552032198842934334468315630118300185674736823138416249050319976963484415297247693379065128409062647558697858754311755198820942301952738504815181699383144109212479727589154041558462397864298844806584523062085983693484509080393661290236229156752303860131304313183036929664103651580671669089366799999557429739087195672444383945457540972559006680199659245076292802107546493930597768625493348044263290582372794395681703775167165588350807499696873551166188653117380130577240321555925782823514276027190260308778028605618083892641071926841572927259422874692019313931248401363828287530587523241297981151463500619009694672338693865829264705059412570494522784289621042634306339322687572833464840208337282124088190647849760010162636660007030637424216641729300822674441352965513448158810192152174296105437554493345717323081121115881664610651911531605180038806473331009910536323211053210668745569937684841818592109349258371704389265271961774667285508251717065)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8478009210553350222332930049,70581019603985004606715928291334,1041729107541934894622727,4736716620163874957330856627724289189897,38803245693227757678421519348375142499002378,2529427459355003072871142133728968144494813825050638,317876188718921790901629089601302459705138784274,38803245692984348953718776664379711219476500,4736724327756878534389210805982197098520,570911751599765191739505286534178844,317868653633804803570082687012907479300544931874,70581019603985004606720223258661,99755560467025858143941892227745792373430159812650,35340325066742077302880592124989790138769482068415160969949552767923038261,471367081909707389612785567350375980653160039568143746826158507533950752532538,550774309668449984940700500914710588,300704261041003239255646219454236814948515817533,64551319513739737081937863485502,536106195756114299248672129610262601,1048517509090578805073994,25962128087993308903481781278222441,8615847119681118952646289514,359572968685790736892893469039371954287,8589250751613568313783789688,568949567130793450269223302164752505,359574915797112685091926811352596949126,3861198504568620571153940222555164178038371583676368704921662295153488333325379728,8615833542823565050775152786,4736604647715057388942800685714453145748,547202842741920384747511863848085654,2529435344572749244123087487774339666451619359074458,123125231877737228443,212684349544309284904552044478621722801,173086936721102477088211796243438059633017740728018968029473,38385009172491852329795865640253066103311717593783602457181937351114180851383322602423345201471396360966197444230694431756171220199715,69235817621356081910089396627756,70580937397474190655024633325874,70580937397621764607614309738828,271177359656683338692977124710313371981,317621480106084227591724967174705234295247583889523840662087754562318854510460202526878796220351684600943526411009945079080471453132499294,1676255429109109260498482363024176711849967727086381413,94768900472,430778139567094323948597224660291342848278328753806715443726898559864822291173910684361815609066864762234471456411893947477882001289987441098683511355607440814548128404441508235,34400957516636542976307060436871565,244597423605431251298635693903765219729,4736600849695190477954437376736152627623,180786690877151461130339104018592573865,2513356829225651000943386245091162480459826290600370,45515866533447165894775914581731763,3169205088866370713557492836788,36961719940942537676195388372331602817165752,4594962609187924065848248369006679647313324274607285597538604592713557414659596546083583110406689669993130348609098066840355187136,4660840517936971705478263832781708601794,2967430406040942752696154964602677319805381,1427132398319101145283808289877215286774898019587686818108156363,3506644424404216646607737297935576439596471612185872893318292530810253209388541999179669715625178144358041935754682015290251315282991423343225923730018991609789876738774136808122879]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12607568318697926102990633514298801204021030705936081057825342697643468216759452205826443754757481462398421934574747937674241763913159315811836244872724671736554116308781134272704735698710161930533210551928327374350868091422114757260894303820134341458358875922786312449678029872139948847215822019893354990821620289151713469042602856582197242939111980451985345943862717557059078001448409689739904124103190229988647722334417389597717681352544745020300583445551417168940162127706847272608277430163484774522801490868657997263667422905660019718096863196708021418723999428730518376421804199417902121895453249253990437328141012183128902945753931061360989557146833062814559107082991087915801411202069700555410177763153511030740733235373765318337429502341332890908897163230855543053942361033324411006202000969056096421635087281078846627509636773213013217965341225245278706296378256134224916675474056588387213826646951128261145816619678371407482864196651473916976148428148852041122959367910247098627365997415229568264151744698975723904482527906861678879539258982659725968073640353709539041125225820666381231926700206037355042432446786304751138990107122488576456205386684764413214704947338408331993831459157618060588757968095014309598270780943581671547391593856336390956424721265904376395448996108870976825276351437151125343001360378702920106485485419891947883154665408439258424236584952191375949921761238118059666832305298826215130359372564507367518041514863851329440889287984987645280613096517103685443883279334398752108439834156654455392628196335581579876518544933029477573294110134450428165348627293603943450279738216168734406640438425218852138285072494277840178662503665518567914699053633909841736199255466961212238798554438242109562137827282935827039541538417317373726439144917511040522576665029540651338674483019738935327885283288325305607820979841523111341384000537142145769618013897142238915084123567090854743488196375626363037529144288348768567432133508126322093750615214391267056535328531904342713925190316340642540063828552517428955939489517999447629948815665451271735045017693048402673990932770253408855349601321085767078479837223037093419797052805518800758930137057531099417269828775797433023599297195802013212515061213298604821809279537547458164518175825252539111537511515056119174620128164079774983592614096546086638088046510018499275188357672949849937788200872824654088003140946727501626067033433565392580872348387982406676620084070704205696218492708589380701756094130210116560870648738119733154687745675945401550112784370449693442384552676545013209533472407383840251727690106547607449322126539391328138253441553605151567317999238398961488532345766700468189561642147422369168931310390531702122937444626311249007968860724400553976692500104738750777599985159039507401734770318229503437775485207607771821646297434027402096392120984519493793457143266401197571804953813351288660382724190133735127881935359882315191484392409470631317621456085311350155716439176610738897529153914183267757324083237846589559771220414098211441214242823974519168557269692311425508628509577900208426832)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [70581019603985004606722370743070,4762839094574145278049285136193348685635615188842108217899344897631820774001721500615302173415320745447622012985559931932695964453,4601143073355558255924246935057416072016,4736724327756878534389499069343697644374,8424813521786187682050583384,2415508027308756684818763802231373031927899413654361,4823762012657854588928693650981648731154788506064489388925926810325497206973907919100245740687190115145826061713826380490144328538,4762839094574145278049285136193348552124202730482501231756653577353009777156972916691299204208765897212118904424561580049298467675,307796251955655624610592909365736883765180738396,37572784662474458889622217725735091779251040,38312214258677607995443701296972292076448609,244597423605431251003613889513977850722,25962752089563983969351706162408291,4199373111055454801342875609957,3169280052007283877461758487399,571981209106621925976810833837260130861669199391111193767363380809064323096647045282376468037152182791926112837569863399615336,575617016934968293271046368031440371580725425147414740473428949183073554948446757684415008694570616858587864503707491870288745,38803182552382612203259091685887377311935345,3169281252668782003083959249778,38803245692984348947674147368062417686670195,30506536734620435123429530490547060,244597423605440923148112684264132619125,126764632968600562550,69017936546041208619382311562103,26773998929513734887271007133182840,2814936043553380802557475767675821804858234,2858492186519260925880787717427088135924604,2814930727371564408624263551956179493170048,2923821084786264716932543426334345320835970,2880264941820384593609231476583078989769604,3169243775968373949579543358341,3861198504568620571155547822673417610423057006010388870067160489168055610040757127,528804409456555926625603736955890568,323717199973948227302137829915133630325571203779517845420300485240523591646341743772650576589120000217750279521283577373663384249309440907,39143768241303996703086943908499962906260869958735509276338246413533347391163102778813717584655733573405277103466148129963546719136657,4823762012657864439881511591039719801790829547632373881566489759512091002437082663977924928413934114046490809114013909160921508758,4823762012657854588928693650981648731154788506064489388925926810325498010541033708453626428116582344637046334147916618505096637339,24544234952197304969755969372621613503771571311315809047263597222447027229076712020891653141762962527514640379347394803903470,12848960475441717924639210811975569468245895325683843967983,308777484752366908594428822798686477779825961968,38645640123739208926596236335020738122740986200012290669477662283612237791836120704801659927889925654808072542507583426372519225043959,323717205519965445938899423645062207880640535033752396403993913194250947131172603197635386797551228503838087814091309210647822224985271289,319628721051660031845199102657689329251141610397751526346589734041951771008846272294266536646015095317408957132912311195109474936442432506,2568159390242981373401249270688964178328989750711265813395785409772007238178223719440577216917604525193473978551725303475390404338773506763773,8533844406099543301054901247]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3597636639944888375302000039182990239054030446479351828055489810365776994289190020237564736988889108347922573725624415011896113192086770830748772105869880987895603716031631292324076879866111345470734950396457641943264390144151604362198080569439215253886207488831333238793069796332267496938272570157355566620726221518425107659939732382397448195014592307134168969569748987794735488557582428652243835006776144066949864138472862047164053063309256685484166339601234385473583954222671987937701244523092451205828410928897239331508023135235103601226302383499802762540986505897920181085816782179554121849126949339078804290327371831017127219330835077414789437110501519519039542512527463596591283657379711012482589734306990688209859512940266559261358117322088396148607170677313282588025577083555100185702861338315000165688961715250427602498090319751630587538865525449794866592074235728076485932900161249160065382397541778597175431381413469629207654580379309139438922545594826221417795856124118158349506215165817620235620766321592409820975552621063199753393485975391051309892745011941158577840648898426028061646970460411398375818315495610487415689345064464847858389842604776775729524195591331591990601764682023941418322304034213051587475659476271918723833325705619210396868347060517994772531554619058734439166737200147356817819099817039914574184527579095979913714306038517086254412117142753339123462822202073274707980615744181759955260233176496306119684325083498381462512967271622756916892014208956259780220408183328260106572947194674018006775752551640677370629671595178630328381101475239371988045279338334194636047390830139054188593679907105659931332974296605305841262005728181291573163914209315341714435615169264447800818125653907234251197614981044273209227438869168614521513559629585296284633412035688651887681434707032632254052070937640238587102802117400601503781466951825112542524681263987007180643528930968574642146864997778796240474798625525265285758682202938516757542391933724616000621749048014165743239969493842260593168147711627507272062502028411072582957898637099546922401032782527239859797890138053122589730734723324687180825487541488715577851989716060789027017374546969316810563322863436796363135168902794399082337507156066071251222228498856149280694237037241343772992332434956819143466641554331633794838038481670821580088266578057068339101638035332603146044265357182777918820800115593202141824523839501865028715898945440019918713303337543683734688898910042956804033934766481107665959900826231361427329792742550164664225286364803381407823928994271610941769792492359292497762448490231856404044035991404143272287329897290643937349273064454848684196954997899285631486552131883018185725700828540844587185812265567522431567925070661571436717286259658220742196059134929943796940911521886178504295554649842577256452042767968552515431475464658857569899353629585181916190820849812421577971549146950673841274089465542862012161178023201960197289299200379887857160970162796489985782499668093751659416)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126767874299082419203,69691375927707477293315879185418,169927331318535662058610930515632577991779709591266640880780006944886970167888259401870775158084012821345930277411265265298156558,4736716620163874959101888202575783832592,21449920371549790054719742193382987583881211775962183515034170474677779831661823301829676014661367261875749253125441303298374874654736244933766188,4823762012657854588928693650981648731154788506064489388925926810325497206973863021769946935349542897947765017499462550242424106368,8207183557138646914501291393,2472506591164683164654126553410762443638145026207106,8262797686615782008771685763,4716808445355342687607065369464410639078871255598332401895424912440460545198217599613262996397610105512451599075995078052622216580,36961719940293262851749994996157522427096453,169927331318535662058610930515632577991779709591266640880780006944885162264499773956334142448266475836186096204571189754063859078,4823762012657854588928693650981648731154788506064489388925926810325497206973833089850726751465695890545056455099652149046579146181,196734181878692968323995854476166868422,38268557045338788196303952632026248545684219512929350676073195624566040940110293863308904207059139767831075458662582179694689889922514,4671454717448582543494134842776641668174343202261883627450341262764409294447054351148163819313802465546862537788152100957748047315,4671454717478858060005289450741376575611291051519361772112285150347894064391541657614337988517347902380459734843656893739800047060,762068185670483504466610386711744789556507252553877690095168840726148394457,39516260439448906974963308550422632797929752811737353076659413231720086319722948432573979684834039628270311307952746377888579614518746,38803245693227757678422257218138090881068509,38803245693227757678422256947869334532697566,25962752089563983807204523095141856,2874856313349172352763096763861702377549281,23417018484317302098922030930371318319526555106,8589247504806682855256206819,39394261618982224070556981264948639624593205570763993205051304428157982850688928019731269580988296194250359105571371606866192836439524,69691377136633296910143003405797,38313239094111395236626066630860337257164262,6344161390467802516865752403648247363190613603539907127363564177483333430020345448991905398908681558609007940659521894413659317666966326740336618983,39516259762444851965592996815812210733101953586366924489782774077212352495891056412922513594937649456628733147209615050131690213191145,570911791224741243513593725497486827,8262794439988825035890601452,319674165115393467610212706368684600478151310552725096343054365176389465494783942374402980190176095713337080547009980678781354530996071920,11539962343645679569573535270407314534514832491440587777767294351479869655660468853551310261918317692884456642424721957576089414104362481,1392042666984348039446539388155288734715543128219717328970768743722792149707873391447557922436871678717626566527303316705207763709427,168444994237529184179896771193843107295125116052444808695735193017195921332221174599362434088132500040294922967682013173683538511586255117454739090933,169927331318535662058610930515632577991779709591266640880780087828019788539749846851285959289444618550672507108763873944765836792,139936580121763212263855666185100415954038625366285894229500846334886563571499997378526976838905887584240152053707733925238752666266680536575]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2020768007908663897219411762746800108616138429357136466507942824812868275700455206114840150829593866248425846558014706826524058172400528548366409356729091065120247206997948434163019910217106317788084166246890243774339059754210193304218549277807622274478039568273403927775141551799790866760595456488921140287997161911586106185786852783219185043943812063569576135817397085554245024416743071505783300053846463629007764710783693453136833784239309306880861441497071771204007593849701941469674438044722326523230433127922821774548412260748348974367901793774827893132884623041631428528502032843403224786882227338618456491261904650586522825369112719346954726915515496293967694901573606972035863015704226660423066022099498599986168633664339944600807054230366041257605478049091319060818308296512060917553528327630850858411307341709669067416276332164629707684330743815653949089339786090677929657955652858511622075561482073782280422651935312508131573733770008629480908995301761091070347479197351532597645517706888185266488440308577575771143707470157893942074176733027828993642892974761628229719214985611650351589915894476371659164900618502465799027359976285119555827095292618396736302154595452107268133089358522573971356036072896233989033665454536755824964264321339306298849374361967846646513248661089087346243477000556680697374945616141636084023099402112542059773861506457739738230804999117790490577260099092647190723019964369124346208406574197976213885246107060877212156632293459663091223826242110832249670378883357228754793700028537790140855269528255493244404507456854487264450797455577142911378409946522501000376328392276176032234227552146475667046045808739473950695969459307662518492651638828569939225896778255630552519626984369175328507278921244274899912088678216780534190641034970560335026905515863257263967927113038763114617748801098573254127481046487622116030278947464791535717477995364753768377019320934415880428807276502316730742465487048421909544109916510741791909511025152736353803331368156705989313817539297440838786685811599224583960445049571971713169403334085943887893355943835733579301170012511897533025692757201071772211576248584704259389510391986903577047627940096001586313879820951250448471692695704253243987152566853775471919417987522870810431126927900412772178665902835590954730285493178203978011738366389836019572136246557283012402240153318288708494440828176367291751650556705918507564023249841885451521235404584828595010042235242787140870310896980332782537362820628577272746589305573355350828538275849441925349045477730958447428647450105971029646517519386282510283102835076188345576870111663393034323373011199954136865139025203070580869295673061954022661067248354269778295570677814572182565002870795453672812184091187792149381144156570232513677607706958220340002432216725186243683590316755017235548330565708385175590079699074749325386941224680277139564335434463747282267489567852883148525363052060558517860591438776127461106033207753584043371829593)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4722653366777495269352516043917138964137,2568159390231886632518439507132483518650172627584590741847276271762732134934852239522085081812593066164040768255852904748317363622484646145716,1392042666323261786516983270911707086243786130712533004435451359949213552050047666587800893970951770429656453941273577791667495349942,4671454717448591162682990304068969354214365108677403488643306677080867908136236529899801334328623712417605793863448527407620927163,35992595756868471630725904132329974140087997,4717485366667383902172392130739836196623655541993687825863972392806823344631832067876924622858917910949295366549948777482760072908,93418401976485155267765264017888906858570514291073600489866545250412121050314217605411207627473847466022777942055310741394929227216799772370,319674148471927928811510994240013905972497134733421786920557339155145281755058250001342002825778410611377437659091820605313505493868719838,765283548991366391953533042834545924985409653072474935215473476349525390124620770460554905139739028939298698144166267019392443012152705895476964,765283548991366391953533042834545924985409653072474935215473476349525389903710965823614070440257546793306739863366165643106204874825319932079846,11403613522520160555147126955308704450509095982797070372335217540703957418387763575224879864014511920354771984651357362983230916874317545,93418401976485155267765264017888906858570514291073600489866545242270489775797321863521938458325437602629920432718592994691202490348081360620,11403613522520160555147126955308704450509095982797070372335217540704092232938073266470928170980338366990513080189791139079950588302175984,4809430484629446253830898845239551029362129755121640595297595102835724964631727608980834224149804303852674491747694749465052294897,547204605563700181110692641332113139,536331471158091329864691399434284788,37897019306326588914510064853931816939030337225836861714452106103161126981287026420199952583554609141543741228850587455378905330986743,169927083291413792299436434437464243926243424159244751517447266890240683864292491438312210783469193538678305034169241440966782712,8153984328254087623691054841,38141014239409220622154017540953435621821698640210131008138850243899724150407243326804134575456209930312134164202580961548039002107642,93418401976485155267765264017888906858570514291073600489866545244984366867296920193810929263084975393783432046425144618110129292619154566912,1392042666323261786516983270911707086243786130712533004430928010364851688443193552248809509362987647215884565473374870468487494610689,1392042666323261786516983270911707086243786130712533004430928010364851688443463274459715020725546833619454590308915111697814023941890,169927083291413792299436434437464243926243424159244751517889005646001833407292590024833720051021119315227672115306636573373738755,313496019315415848696098572648008242022726150828197112041903841767359470882790729450172508227601126655736138841387966206283600893227151109,1392042666323261786516983270911707086243786130712533004435451359949213552049287545803818298173717912977418140835414382639655858319110,11403613522520160555147126955308704450509095982797070372335219350176450280659266608458069696676616430033631903122318436786578085208239880,11403613522520160555147126955308704450509095982797070372335219350176450280659266976289924579063380010390851918707143140130910049516236553,1392042666323261786516983270911707086243786130712533004435451359949213552049287545805279933615520671693358567340376753453010966916874,39022725233812658961802604417796017259447812571236424494826397259302873049467635897828295561200884993233256969193440698499323624795915,93418401976485155267765264017888906858570514291073600490170102093447923518308802864898286198242502326555440001063428293627162345593458765581,359574915797112687895976038938664185614,1397595452920182103019820185242551650775890529413570798637439155896674190163193713053824912294818788269793436011939336393497971371803,39021679390385555285299174571625484773041120848755600364794991402136845317553436826210386611590364846218859524292386699520711344631580,93418401976485155267765264017888906858570514291073600489866545250412231532211866916173337302890562601172406232419921762284000914501680607038,546034762331604668467948157996973867548404315584763155910440915594543895790621824958737791527393357861658157765587696586174289,553306377988297403056419226385334348986516767097370249322572052342562359494221249762814872842230225994981661097862953527521107,304842328739024134570701087602343925304860454742,11403613522520160555147126955308704450509095982797070372335217540703957418391580249263372728180462471582155631639754164076418093570699106,11403613522520160555147126955308704450509095982797070372298162262013211856959455993826903473209988656555293572812673781708872884999532394,4671454717448581311730172364010898283578324067109518996002743727894274112673007908225763580196703052879267793406024402439579479928,1392042666323261786516983270911707086243786130712533004430928010499658004198910547111060684324657322171963871950434332142045075976063,2618770624282033592823898064814494788055856076977030708885952386148041511920443940718019542427658522804391223385807896567791394425070030008194,4671454717448581311730172364010898283578324067109518996002743727894274112673019880847176594953408977465417405196521423838971539363,2568159390231881893821167549423336385990583772508811947279684996809604977560896646966210664183311427258892269735467270044570148476334674915237,313531282136032307443912643824645761727428613005828763329528746791602475138339816652658069520500757861635508169745853274281039246554935207,4671454717448581311730172364011172157178308764601872919145966339836273970272657089949976542515186970817023079050709583115669581736,38268557045338838630871884016959640263189307893830966105350137796611450237474578454964957546290372638214561456433390529578560328413111,4671993065014136927398276810197103237651945429655854114656153320986503763499674966854620664312776162805561799169321746261367435198,4671980174422745517550597247848596598616668775764536311172377270334995912586745858783377073123172588357507271140687258305880502227,52094465102693791611739376816251653242814688047014961708946259040888396117246078655891819499053825176364491897697516440638494097529884043543132801948247153225775359883063295]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 509410973167283957321102475620127400373622140851570453934498846221136552004837100602398783013220375006156063243600703540626349446214879369435906072533259454218453377129008280414518212615308362726743495822108090307981405271981459533264867051558047174593673314347661684031885782443800625087659249793161501168030923552744931147273849543504134309193495411952723126410699258426012720223889810540223981784721726319958063438361042368557905081704574331214785931180477983705282337807501846980887870135618171463223805162322769562329736979285132382213673838454866377269172085236398826355830514497725834037208338242095482214529624319705944332296240029051651912352329984223286839051744939103467976769014414103913560848414435770501149708361524812035585542660212038867355641688326543753264046243377816567220944931745112859092665477745034078135785353446674348592458703285387908271491612174398511929158522236998886824146830398622202370593914714024751944255177026799105342021889343201553267899458147862769509331442553430096552740334717751635681439358056308195273501593093451369548425272536234580480174721682004098860754909002103879354191485775322887410597948413458470082893704697793201077951982212664963231293004241237618983313062690853729275856954273982012210833775858193420271807963865487595921444409807485866470224813755676356103115895901058290304749716179728182555766394778502097514199360945578962839684419980594216010898983964217230198720641481270499107045890731350035053876601263442953238400581480458941598192048162099001776951206946112702450582525406505303631873770233052144278616271587063624434121998662863516709634782772075296681240347181490178586518226002707701177621181200851686266412626669918394116194162216615572287346964405549227362796068205631818505183084380875288865762734967517088672052512031869824545518627478396508247861115390504326703051133491538542149549492993294528567951049318308891688725417736189692427928182773602905045779233976895495869444477802568382422968920112509391632948405946482959778441595460687553749963766755095370118444592022243136623755192365231760639161604928472599308914102010442237357224277624137153682269003687984598151893294404537567259599511276188259559821027408010315898843325495992609913123838471315115023460235234149371973331332655821028053173956688991967931968199228229957776026898491907645547544092030154966902504461118586302823050686715198597592862490980583908171213725455905680257563040678489334228606653949869099289152499810605478590231109418259026522315256601982741669767232428756366835862551410683952166621493706350663404661624988660602361562509664144079521815641347993220622411446346706633049906465283264439975287256654581457178543009439361514334676780855641529803766950327251791134514149173649358202280641844067878430441390362644412113442336946224417844682882554371128481620639631746860818940161777658803526390944037254025261156213041670981631017713632518372965833896692506227190875451330388035746890452864824064595203186124147248122465875703228852065115017491981541997349736737462175787051576490836491231427771702514851722149165283154912762313340125958361664289466477441696113761983011986049638951736810802049257427927875488125127181307897373442980236657560680)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2532110859325733666113561904988650142047456266868781321010697884712229428653307131503704188532577547816632918402626859281]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 274 s16 12288 (Replay.Compact.unpack 274 12288 25024703050781734284054146065974022034956469974535346689023778738471468092404807220719995172499723652829589277794181631616190479172395852634125653528874370712702273995027551858063827214645135589805163230304165355932957948255840551122961661364847220793048459039457998300001310683509330587326997672734831882883460838526489695985166091998186350270535084113092508995105587572150263889093999731507088292260996866295781190341011516993427770215427358419063651775566038555725384298204720253253351213845262245796988492411241607130997186463806653281468592933459121403377178759477888856391302044608741787675192398642750154386360342106200075157836033600311099468877998559221625336479503659526343842171753820441112174182222408029350921973090035192492529484431963121772399317599163927026129495687777259956352073755476375340702687934232688586998289228023565423828892164396724775279303931884156961700689007088639992023499831989588265620123198463676212753018612425243237794286184444392449392440070551655314157265978231387735200993902598215833146910438158090370968343176004593162716082774718575905410284316373104883885775840401646781150898357325636423390341289958173771247586872820610123758518369742603160250033584193320058530048345852680041776555119661773333405236279238117451841911285653646215437930104407305891097430340818089386523600961413719807770503143879735369442799951204915304200253196861278018695494310712258462894493146057722945106706363952075657231029544508941300464538438273331777655535240176927992028387092618956226574978166546122093698710370370212392607932591150602221025178599565203829)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3620269878370480917692427983296544883111332112611729973407932969017355010664 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12561
  rw [show get s17 12561 = 3620269878370480917692427983296544883111332112611729973407932969017355010664 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3620269878370480917692427983296544883111332112611729973407932969017355010664)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b79 : f 79 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3620269878370480917692427983296544883111332112611729973407932969017355010664 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3620269878370480917692427983296544883111332112611729973407932969017355010664 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=65 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=159 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b29,b32,b33,b49,b51,b60,b61,b65,b67,b72,b76,b77,b78,b79,b86,b90,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b22 b26 b29 b32 b33 b49 b51 b60 b61 b65 b67 b72 b76 b77 b78 b79 b86 b90 b102 b112 b113 b120 b125
