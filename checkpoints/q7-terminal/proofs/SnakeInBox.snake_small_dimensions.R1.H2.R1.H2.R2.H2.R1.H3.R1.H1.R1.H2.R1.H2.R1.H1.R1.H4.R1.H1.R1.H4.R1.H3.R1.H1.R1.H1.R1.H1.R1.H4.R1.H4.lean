import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 95111044505637) (leaf 4211067)) (.fork (leaf 4309349) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 1223161534459014884902751813742) (leaf 66526426882121))) (.fork (.fork (leaf 70926889590849) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 57842559)) (.fork (leaf 72022508068867) (leaf 25841409253391)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 4309325) (leaf 470490374939)) (.fork (leaf 97318524526761) (leaf 4210995))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41233498071043))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 141303419363561) (leaf 57236277)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 54225993848))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4473219))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))))) :=
  ⟨⟨⟨(monoC true 17 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 452503003883) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 70926621089857))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258280467) (.fork (leaf 67627146567755) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 140204444672183) (leaf 4424189))) (.fork (.fork (leaf 4538837) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 53598585) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 99509627953203)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4292893))) (.fork (.fork (leaf 102815008776219) (leaf 28039358603267)) (.fork (leaf 4227393) (leaf 4563499))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 4325757) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (.fork (leaf 57285435) (leaf 62125695672337)) (.fork (leaf 4325659) (leaf 62129454063689))))) :=
  ⟨⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 476933612333)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 43756789853) (leaf 139104664330421)) (.fork (leaf 4571523) (leaf 52228882915343))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257344075) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 450892194535)) (.fork (leaf 4424185) (leaf 58384741)))) (.fork (.fork (leaf 4571561) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4292987) (leaf 49796268086)) (.fork (leaf 55220799) (leaf 134702591025205))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (.fork (leaf 4407791) (leaf 57056031)) (.fork (leaf 70926889525313) (leaf 15940131898786537499)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 18143082831881) (leaf 136901614280873))) (.fork (.fork (leaf 44964896879) (leaf 35738356211743)) (.fork (leaf 4440533) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 67626206978075) (leaf 123709622493337)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 7194383321030331514884))))) :=
  ⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 53205321)) (.fork (leaf 4358513) (leaf 141303419363505))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 851768033450251791294590943256) (.fork (leaf 141304224751841) (leaf 4210971))) (.fork (.fork (leaf 461496689413) (leaf 70927023349823)) (.fork (leaf 4489679) (leaf 44535388905489)))) (.fork (.fork (leaf 58203051) (.fork (leaf 4334095) (leaf 4391295))) (.fork (.fork (leaf 457201197817) (leaf 647)) (.fork (leaf 55528894341157) (leaf 69826975162455))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 464852542219) (leaf 99515801968661)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 127008828317795) (leaf 137997233119323))) (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 140204578660475) (leaf 70926889607261))) (.fork (.fork (leaf 117111747322053) (leaf 50601672770)) (.fork (leaf 1079557465668652625655670014100) (leaf 53008689)))) (.fork (.fork (leaf 112713566101581) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 123709890896077) (leaf 69827109511271))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 136904298930329))) (.fork (.fork (leaf 4432411) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 72020360519683) (leaf 1158785629363652716749034520660)) (.fork (leaf 70927023825015) (leaf 52212482138))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56630687948871) (.fork (leaf 118208171548823) (leaf 631))) (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 4227417) (.fork (leaf 123709622509721) (leaf 69826572574823))) (.fork (.fork (leaf 16516663028424859803) (leaf 4260169)) (.fork (leaf 138004481728715) (leaf 124801482776611))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 62127843385361) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 85214097530891) (.fork (leaf 132506789388457) (leaf 655))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 101716972740661))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 4432411))))) :=
  ⟨⟨⟨(monoC true 23 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 35738356211759) (leaf 473846227747)))) (.fork (.fork (leaf 72022508199939) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 132507057627309)) (.fork (leaf 56531679) (leaf 4309265))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 4424161)) (.fork (leaf 54532587) (leaf 4227449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 4227373) (leaf 940910596906454227163330347068)) (.fork (leaf 56631493189671) (leaf 55401045)))) (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 434515632827))) (.fork (.fork (leaf 35736342732817) (leaf 114912724033613)) (.fork (leaf 4309361) (leaf 68726792233005))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 54303183)) (.fork (leaf 4407759) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 4301323) (leaf 54494462076))) (.fork (.fork (leaf 136905372803303) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 9 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 57731273482279) (leaf 55253571)))) (.fork (.fork (leaf 40669405231) (.fork (leaf 139103322218701) (leaf 52822711))) (.fork (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 66526426865737))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 443509318355)) (.fork (leaf 58006419) (leaf 107211175518211)))) (.fork (.fork (leaf 4440573) (.fork (leaf 61026049810447) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 140202833862815)) (.fork (leaf 4530727) (leaf 136904298930377))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4325661) (leaf 16480616639220310139))) (.fork (.fork (leaf 120407194820635) (leaf 45631544647683)) (.fork (leaf 46843117578) (leaf 4260161)))) (.fork (.fork (leaf 4588001) (.fork (leaf 4391289) (leaf 4407719))) (.fork (.fork (leaf 58384685) (leaf 4522491)) (.fork (leaf 4358525) (leaf 4309351))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 436126442177) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 16228362279233740827)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58383297) (.fork (leaf 66526426882133) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 653) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 4596271))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 42336097181701) (leaf 129207851311203))))) :=
  ⟨⟨⟨(monoC true 31 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 95111044505643) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384743) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4555235)) (.fork (leaf 452368769771) (leaf 599))))) :=
  ⟨⟨⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845))) (.fork (.fork (leaf 4210991) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 54122937) (leaf 140204444672231))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 34637770743823))) (.fork (.fork (leaf 4473301) (leaf 118211393167559)) (.fork (leaf 455590388467) (leaf 123710025162911)))) (.fork (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 4227357) (leaf 69826438291503))))) :=
  ⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 14844816416771))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465)))) (.fork (.fork (leaf 4571535) (.fork (leaf 54680061) (leaf 4301323))) (.fork (.fork (leaf 58384669) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4309293))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4211047) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 24740957888517) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 35737416605713)) (.fork (leaf 4243739) (leaf 812149115899509319876720771140))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622067353) (.fork (leaf 56351433) (leaf 5218911))) (.fork (.fork (leaf 113811198828687) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 476799378221)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 472369652513))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 48185458718)) (.fork (leaf 54431396159491) (leaf 127008828055651)))) (.fork (.fork (leaf 55024167) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 117110136316053))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 14844413698051) (leaf 4424117))) (.fork (.fork (leaf 139103053717709) (leaf 4227441)) (.fork (leaf 88521357615255) (leaf 467805692693)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681))))) :=
  ⟨⟨⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 53746059)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 138005152948451) (leaf 40133315338245))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 18144022454295) (leaf 4473289))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 137997098901611) (leaf 72022508003331)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 70927023825007) (leaf 66528037642343))) (.fork (.fork (leaf 42414448713) (leaf 53401953)) (.fork (leaf 130305886822477) (leaf 66528306044981))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 4227345) (leaf 124802288148579)))) (.fork (.fork (leaf 133) (.fork (leaf 1188499817268455153417690808416) (leaf 131405532487823))) (.fork (.fork (leaf 54483429) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 57826173)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 124802288082979))) (.fork (.fork (leaf 734096635537178628) (leaf 792339658304644129070137147424)) (.fork (leaf 4456929) (leaf 132506252353743))))) :=
  ⟨⟨⟨(endC h 61 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 53188935) (leaf 4334095))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 851768033450251791294456725528) (leaf 141304224751857))) (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 4325719) (leaf 122609976631495))))) :=
  ⟨⟨⟨(monoC true 25 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 133606166782051))))) :=
  ⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 4211027))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (leaf 70926889607277) (.fork (leaf 124808731320451) (leaf 65428391780451))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 432904823479) (leaf 130305886871629))))) :=
  ⟨⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 141304358969585))) (.fork (.fork (leaf 85218258280459) (leaf 62129722662957)) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 475188568873))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4555249) (leaf 123709622395033)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 4309323) (leaf 56695539)) (.fork (leaf 4292929) (leaf 127008962797667))))) :=
  ⟨⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 58384687) (leaf 72019286777859)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 53385567))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 4522393) (leaf 124801482776643))))) :=
  ⟨⟨⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 985452865374135659451705769998) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 7147429601283) (leaf 70927023743041)))) (.fork (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 441898509007) (leaf 57809787))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (.fork (leaf 55237185) (leaf 4374837)) (.fork (leaf 139103322218709) (leaf 52642485))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 44531361898505) (leaf 45099130993)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573))) (.fork (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)) (.fork (leaf 61027123585067) (leaf 4522453))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 140202833862863)) (.fork (leaf 4489713) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 119311307448473)) (.fork (leaf 4243741) (leaf 61029808201775))) (.fork (.fork (leaf 4211019) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 4358445) (leaf 4260199))) (.fork (.fork (leaf 4555237) (leaf 42334217674757)) (.fork (leaf 625) (leaf 53221707)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 4424089) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 2163392811492445440261135065858036871672676356))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538831) (.fork (leaf 58219437) (leaf 4366867))) (.fork (.fork (leaf 140204578889967) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649)))) (.fork (.fork (leaf 827006209981051255601953849414) (.fork (leaf 139104664461493) (leaf 123708011454617))) (.fork (.fork (leaf 4571571) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011)))) (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 23641312026627) (leaf 69825364418639)) (.fork (leaf 53025075) (leaf 4260209))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 54429248413699) (leaf 138005287166179))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57629541) (.fork (leaf 53332555702301) (leaf 99509896421429))) (.fork (.fork (leaf 4465183) (leaf 4506057)) (.fork (leaf 140203907735783) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨(monoC true 27 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(endC h 31 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 4309321))) (.fork (.fork (leaf 132507057823917) (leaf 56515293)) (.fork (leaf 4260113) (leaf 140200551833759)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 123709085573321))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 747768376060022817247728025614) (leaf 85218258296859))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 53975463) (leaf 473711993635)) (.fork (leaf 138003542139035) (leaf 112705378295877)))) (.fork (.fork (.fork (leaf 56924943) (leaf 55531042086981)) (.fork (leaf 4407779) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 95111044505637) (leaf 4211067)) (.fork (leaf 4309349) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 1223161534459014884902751813742) (leaf 66526426882121))) (.fork (.fork (leaf 70926889590849) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 57842559)) (.fork (leaf 72022508068867) (leaf 25841409253391)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 4309325) (leaf 470490374939)) (.fork (leaf 97318524526761) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 141303419363561) (leaf 57236277)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 54225993848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4473219))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555)))) (.fork (.fork (leaf 95115071037477) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 452503003883) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (.fork (leaf 67627146567755) (leaf 460020114175))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 140204444672183) (leaf 4424189))) (.fork (.fork (leaf 4538837) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 53598585) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 99509627953203)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4292893))) (.fork (.fork (leaf 102815008776219) (leaf 28039358603267)) (.fork (leaf 4227393) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 4325757) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (.fork (leaf 57285435) (leaf 62125695672337)) (.fork (leaf 4325659) (leaf 62129454063689))))) (.fork (.fork (.fork (leaf 4456857) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (.fork (leaf 54352341) (leaf 4587983)) (.fork (leaf 62127843418129) (leaf 476933612333)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 43756789853) (leaf 139104664330421)) (.fork (leaf 4571523) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 112707257344075) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 450892194535)) (.fork (leaf 4424185) (leaf 58384741)))) (.fork (.fork (leaf 4571561) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4292987) (leaf 49796268086)) (.fork (leaf 55220799) (leaf 134702591025205))))) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (.fork (leaf 4407791) (leaf 57056031)) (.fork (leaf 70926889525313) (leaf 15940131898786537499)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 18143082831881) (leaf 136901614280873))) (.fork (.fork (leaf 44964896879) (leaf 35738356211743)) (.fork (leaf 4440533) (leaf 55614063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 67626206978075) (leaf 123709622493337)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 7194383321030331514884))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 53205321)) (.fork (leaf 4358513) (leaf 141303419363505)))))) (.fork (.fork (.fork (.fork (leaf 851768033450251791294590943256) (.fork (leaf 141304224751841) (leaf 4210971))) (.fork (.fork (leaf 461496689413) (leaf 70927023349823)) (.fork (leaf 4489679) (leaf 44535388905489)))) (.fork (.fork (leaf 58203051) (.fork (leaf 4334095) (leaf 4391295))) (.fork (.fork (leaf 457201197817) (leaf 647)) (.fork (leaf 55528894341157) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 464852542219) (leaf 99515801968661)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 127008828317795) (leaf 137997233119323))) (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 140204578660475) (leaf 70926889607261))) (.fork (.fork (leaf 117111747322053) (leaf 50601672770)) (.fork (leaf 1079557465668652625655670014100) (leaf 53008689)))) (.fork (.fork (leaf 112713566101581) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 123709890896077) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 136904298930329))) (.fork (.fork (leaf 4432411) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 464449839883)))) (.fork (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 72020360519683) (leaf 1158785629363652716749034520660)) (.fork (leaf 70927023825015) (leaf 52212482138))))) (.fork (.fork (.fork (leaf 56630687948871) (.fork (leaf 118208171548823) (leaf 631))) (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 4227417) (.fork (leaf 123709622509721) (leaf 69826572574823))) (.fork (.fork (leaf 16516663028424859803) (leaf 4260169)) (.fork (leaf 138004481728715) (leaf 124801482776611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 62127843385361) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 85214097530891) (.fork (leaf 132506789388457) (leaf 655))) (.fork (.fork (leaf 53959077) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 101716972740661))))) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 35738356211759) (leaf 473846227747)))) (.fork (.fork (leaf 72022508199939) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))))) (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 132507057627309)) (.fork (leaf 56531679) (leaf 4309265))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 4424161)) (.fork (leaf 54532587) (leaf 4227449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 4227373) (leaf 940910596906454227163330347068)) (.fork (leaf 56631493189671) (leaf 55401045)))) (.fork (.fork (leaf 615) (.fork (leaf 767577834835439090877182820374) (leaf 434515632827))) (.fork (.fork (leaf 35736342732817) (leaf 114912724033613)) (.fork (leaf 4309361) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 54303183)) (.fork (leaf 4407759) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 4301323) (leaf 54494462076))) (.fork (.fork (leaf 136905372803303) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 57731273482279) (leaf 55253571)))) (.fork (.fork (leaf 40669405231) (.fork (leaf 139103322218701) (leaf 52822711))) (.fork (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 66526426865737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 443509318355)) (.fork (leaf 58006419) (leaf 107211175518211)))) (.fork (.fork (leaf 4440573) (.fork (leaf 61026049810447) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 140202833862815)) (.fork (leaf 4530727) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4325661) (leaf 16480616639220310139))) (.fork (.fork (leaf 120407194820635) (leaf 45631544647683)) (.fork (leaf 46843117578) (leaf 4260161)))) (.fork (.fork (leaf 4588001) (.fork (leaf 4391289) (leaf 4407719))) (.fork (.fork (leaf 58384685) (leaf 4522491)) (.fork (leaf 4358525) (leaf 4309351)))))) (.fork (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 4210999))) (.fork (.fork (leaf 436126442177) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 16228362279233740827)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))))) (.fork (.fork (.fork (leaf 58383297) (.fork (leaf 66526426882133) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 653) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 4596271))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 42336097181701) (leaf 129207851311203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 95111044505643) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384743) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4555235)) (.fork (leaf 452368769771) (leaf 599))))) (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845))) (.fork (.fork (leaf 4210991) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (.fork (leaf 136901614280857) (leaf 671)) (.fork (leaf 54122937) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 34637770743823))) (.fork (.fork (leaf 4473301) (leaf 118211393167559)) (.fork (leaf 455590388467) (leaf 123710025162911)))) (.fork (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 4227357) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 14844816416771))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465)))) (.fork (.fork (leaf 4571535) (.fork (leaf 54680061) (leaf 4301323))) (.fork (.fork (leaf 58384669) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4309293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4211047) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 24740957888517) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 122606218076311))) (.fork (.fork (leaf 57269049) (leaf 35737416605713)) (.fork (leaf 4243739) (leaf 812149115899509319876720771140))))) (.fork (.fork (.fork (leaf 123709622067353) (.fork (leaf 56351433) (leaf 5218911))) (.fork (.fork (leaf 113811198828687) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 476799378221)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 472369652513)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 48185458718)) (.fork (leaf 54431396159491) (leaf 127008828055651)))) (.fork (.fork (leaf 55024167) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 452771472107) (.fork (leaf 14844413698051) (leaf 4424117))) (.fork (.fork (leaf 139103053717709) (leaf 4227441)) (.fork (leaf 88521357615255) (leaf 467805692693)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493))) (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 53746059)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 138005152948451) (leaf 40133315338245))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 18144022454295) (leaf 4473289))))) (.fork (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 137997098901611) (leaf 72022508003331)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 70927023825007) (leaf 66528037642343))) (.fork (.fork (leaf 42414448713) (leaf 53401953)) (.fork (leaf 130305886822477) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 4227345) (leaf 124802288148579)))) (.fork (.fork (leaf 133) (.fork (leaf 1188499817268455153417690808416) (leaf 131405532487823))) (.fork (.fork (leaf 54483429) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 57826173)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 124802288082979))) (.fork (.fork (leaf 734096635537178628) (leaf 792339658304644129070137147424)) (.fork (leaf 4456929) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 53188935) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 851768033450251791294456725528) (leaf 141304224751857))) (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 4325719) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 133606166782051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 4211027))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (leaf 70926889607277) (.fork (leaf 124808731320451) (leaf 65428391780451))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 432904823479) (leaf 130305886871629))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 141304358969585))) (.fork (.fork (leaf 85218258280459) (leaf 62129722662957)) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 475188568873))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392)))))) (.fork (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4555249) (leaf 123709622395033)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 4309323) (leaf 56695539)) (.fork (leaf 4292929) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 132506252353741) (leaf 137997233135739))) (.fork (.fork (leaf 58384687) (leaf 72019286777859)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 53385567))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 4522393) (leaf 124801482776643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 985452865374135659451705769998) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 7147429601283) (leaf 70927023743041)))) (.fork (.fork (leaf 85214097530899) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 441898509007) (leaf 57809787))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (.fork (leaf 55237185) (leaf 4374837)) (.fork (leaf 139103322218709) (leaf 52642485)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 44531361898505) (leaf 45099130993)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573))) (.fork (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)) (.fork (leaf 61027123585067) (leaf 4522453))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 140202833862863)) (.fork (leaf 4489713) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 119311307448473)) (.fork (leaf 4243741) (leaf 61029808201775))) (.fork (.fork (leaf 4211019) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 4358445) (leaf 4260199))) (.fork (.fork (leaf 4555237) (leaf 42334217674757)) (.fork (leaf 625) (leaf 53221707)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 4424089) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 2163392811492445440261135065858036871672676356))))) (.fork (.fork (.fork (leaf 4538831) (.fork (leaf 58219437) (leaf 4366867))) (.fork (.fork (leaf 140204578889967) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649)))) (.fork (.fork (leaf 827006209981051255601953849414) (.fork (leaf 139104664461493) (leaf 123708011454617))) (.fork (.fork (leaf 4571571) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011)))) (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 23641312026627) (leaf 69825364418639)) (.fork (leaf 53025075) (leaf 4260209))))) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 58039191) (leaf 4268551))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 54429248413699) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57629541) (.fork (leaf 53332555702301) (leaf 99509896421429))) (.fork (.fork (leaf 4465183) (leaf 4506057)) (.fork (leaf 140203907735783) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 4309321))) (.fork (.fork (leaf 132507057823917) (leaf 56515293)) (.fork (leaf 4260113) (leaf 140200551833759)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 123709085573321))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 747768376060022817247728025614) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 53975463) (leaf 473711993635)) (.fork (leaf 138003542139035) (leaf 112705378295877)))) (.fork (.fork (.fork (leaf 56924943) (leaf 55531042086981)) (.fork (leaf 4407779) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,525234645943982421581497756935098401,7965368879938467618546880552,8151543455024211180292771898,7150500046082505088912561639486,14183886583664705,127596536662731886676,7824188272165554867971133533,7850784640197076709814669406,14383355602767972,293746265202860218650100617160632342501962911849,127596536630518583408,24056914305658166284403,116292382422731106390132,8451416384296620163979120759,8448998237527640862274719865,8448998237509485726276882554,38133178422389894449331625460338814,8451416384296690532723298432,8427238163070387895835660417,559878120757257931113495510918467744,126803903128046244025,284473939940964259350765551810427064514,8212023098997335974059544772,8151540208397254207411687621,122692978674097197254,8313575523995877288760840399,3347527697054273456135469600977,3822993396831870252159535780050,36775956691,38386766036,43219194069,44830003414,49125494999,51273240792,51810177241,52884050138,53420986587,53957923036,54494859485,55568732382,56105668831,56642605280,57179541729,58253414626,59327287523,59864223972,60401160421,62548906214,64159715559,64696652008,66844397801,68992143594,8653571245969781760964746436682851122103324907,1895449268461,1901354979566,1907260625135,1363649007937712887266588346776527112797759328612246064916959496,127989809984170758410,70363060031578063471875343061268,15624128417435925,15575371702440214,1038482444534174224814361,8451416384314775299976958261,303476245283290184458277178,14334971185566014,1761687081281,65232436786385990002377797505350,166412478611714281266924523848712408965774484396119318172001,135575277923,146312696164,145238757733,307069923255141355973199612824554770790,65232467945002783868287072440683,64115557366208791591405985304941,281811021314179117142555161706762604910,37971087502987729356439623719227762,121467850038112489843,118260847290719539573,121467608145554379131,117432083801528930698,2463393257448241758764003238327989992810406324834712,1546346762942753162776418475827936876466587,4377205961516552059888713082933560316316,244597424051107799771622916636940865950,252573684006177816238196290913606439327,8153984033592630577723019682,125910552996,8560440773122258826367439273,148461097386,146850484651,150606221741,7923030256829844019794645782959,1840079802800,20317811505567605945190696984036569070893031815450300876,959924146214113622600290766,36445706319060404449300821814742605090623954,36565485712216574788439929676558587501056467,7356828727185507732824659269435200897831558848760349331925,1550529381902575967237829418221900650523489432513155544,3644632100508856551023087981017,20174131254309489109441752235308088125890412890625774054,69471743202997441995268015886825,89162127092199144606650601701643293897115918668268,166443439833707032866224140924596245444483104078324285149681,8482855539588811134073934324,15324652449206773,15271869448294902,1797660381689,1803565961722,15320253865824763,309730488805485317272237347229064040958,127593343831310701055]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5777899336696766094306926898213546657582130961902595807712718750322504085546804559415992433116696345586239462258416343313587671489319417199621794178465242392077059536976159304575372206540774692690925017960666606361601618852587852340432453334966137140925310282477213725788158927144866409868928389431866400659871321559328175643894521073235469495444787027789801889139945705942159901404660506086515614980246684960609476364183507953871636818729099486196209692169138303859550311350755923175602441901971414959411861050936161282292527573041262298037481932814671599160065660535513143334645465972505503057032413925412139264398118717520169893307704880998961072306839769079918971353023704839167854259839678105343308446779188089528148227573592675514121625776941864723618248981855129723793529757148456593528867585230957501864422452934523748553383236455913725551700043425937842833510569779469010650685103570071675590119286854562709005484388688836149949304607106962769271280773833620359162442870622160338169517299425242847239624033020631366344982280930461544500846502890915973460921960461617040545882533692274647053914015854420081826272589589203123767392184309953693798432692334229475596567368035915690885367061479802467134126584671611107541667373774911810987129603434746142259603886290465813942385997648444587015337201082996924923107311122616422721520890669099876994610151931888496289255704385232410655147113047143463023305551252759128272528188474821177205512582029867498602847188591560941445879090643702289014647013406150055260461679990343267652994398271388636239031503666847966640133355966089936675420273728042268842885390025758257726765644497695945325979785666107664966041075844416071041908208948746740004445953927496260232220829488121815520819027111965381491715764046788768551546575642372138360740138179150860313583623498583998352480231298106167582223753673635587500878850303539992472166715954487330468465493106256552093616738110349949334239598818741472965066533645007839777310051689106929525043234425928235588834199339274038348428420512838155561356831987162024785650079296297657722025739451623244647205572784873894755396439671557252801771130853503745679320601607882773208680194022958525871563751571173428189650905014705535759823884954700239245173288587484243143122640439447780514111716993531502940031812515290612276887332252540783249012659189006209384532018034486757227798706993573237805712989114054818111156038826461134000606173585361122903591641700220786823917064112043231494944078636056944354221791225532644185399230166784501462850823249189907599245478104962353729844312470364841850759176397565106409568924639230345943507190987891157718712668636312662109109528887079361461837728513412583103088863173485927175096881538671599145651316422835711161065955163957337001863601813504840565026989016039338646888359195048475783300762801767359223190136824187938577367709136794869377436110821057193202190677899557671282625289042507194512232563954270751052305842983854362029824361597689799254022851962523368657634979905681587674323251598646507564190169621779175642206783678508442299538280307086209280578982770955775288067432665767122691487613442152274641648352808296258078501983024361734199692693897774588139369052823489222)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1031704150026294503215617,1798198039046,311057201673539447808240220712296157709,150605697550,148997968407,126769088193474859545,122729011869162672666,1846523040285,1852427899423,68798059615363537617294771622442,121503641340619854379,1834710438444,306806014093868873628156406454549713856738529839,212692056859965926832136634949943956018,15478992077165109,1028742545615871454319160,1022249291701925692150330,1898760146807521203432079016517943418373995423383598942158812857068904372754168747545443898538493842020,15223485031092837,903491480901466350785063431140413410432439760166409413345539789419,25151980588367353846827924534792812,303082239347012352869539428751481508461,14682447462109808,129132892786,93349228405067553192398705231561427944952463548869814597770494520332940,8451718616184010128357429902,281811021314183953288591506789509632655,93547390294870794842073838645457079940758870954643,337644682622688423273093138116352283284,121467801659600867989,166461060539271592683909710299869022648258902849980047921815,15474204284392088,15421421283807897,20786951316684110793307007676189900445904370156435051179,309838915647583138403764465936823521795236958903,148459786941,123125328636371276478,145776218815,15131114779873987,69235813989854400959545846600389,119089606531404501702,68144427271964525685552381039307,64907355517322089671424339678335692,126764729727234609869,38682501290526603175637321275183071092642515,4721985020816235739213540194724495856343,3533396426575448058834717316399511423142121095812029719552634369097634761874597695583425274,1544543071196068588884867125147094755274978732817126141,427196129710560897276319486232565644449640225483650316838276926098126110634360099312400,88066000847858773580431274631656733483131696583441,3268289863133344097525284803346,567164517003175083675500926750266133,730416145139295392617681729139864373028979547398476566,171414622106772220261703804019724739506999586304018442621745,125911405362,70581075013579181215741166588725,70581075010332554258768285504310,57003381317803621266705598980817587093056845648698,170286705187007209466670502004143540241854773528434598122320,1051739546661867618931540,567179788214572678761046820105851740,147386045277,3693336544184603487,37808897559263344393583660550427488,431322805978448249369472328662049734270278454078616909125077437633988618392895226123153,8748265814196692622416851413989015478470848974548044383010925479560677973044636016867660620486991919381972182376747972,122688934854,225985959985051634747715398348646781896,3307929333751311697785712350154,1051739511868956834993100,316886800124171880107262979410813954474671969236,21332293111556207734601726883917981499227096578043286485,93309657408290864590262385576234304319953998826263781610931519125296086,68798139404467632182838824670171,15025548778312668,126332331384838099933,231849002254208104281469168778100181170771984716321652188151839909379881511047910071823286731969531,15570967213478909,1048491263616265493517311]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 272031470677222936160437909022819163477894429034900345494014332384550286170091253383852005392991681032048080103300161321229673829698348356345938982021186668742132245990336234199851940650939267639712841019619884071027542970813082100102510396654085095789366552008990427575959119795864489893079027332555861956603005370193381838481613364295021637236594471079431189128657854393269641254176815670426632994487816833646516738124662287267894899760373838410027442739208729537456288530012971814083571543911387887094475959247581597712876816540010521092230239187018489996455308878205833006892968711725761638761425323243151219941917288087276964880424970214100515380650978688388740791210118101592013800822349113700099633038728065361266520019090814997974373596739649632520484891259350789200856012625730511328735244409640576504352220615401854944627361426408414112538484595638636073675858546494537559224201488901202045306778485853799242191172748063779566112970992607775654789963997602333620935388079109370881850944280768588435811240740932286729514960938176371853993381816394987183610728720943039858934263336849267934581960266516810304089767039006584425752069023611908859774465075862287384933181287254805387874340850131270471167302595554567994302148809533445519648466713470087201274146077260474841647753250216191839751365864441216425488593972144618064532805912448022284827625723824179125804927492941666500652220198300477235597936641510604202753675448220209818562947672294161173211722463737748513264662919237768395930788300918938622001158922335696802022070755867969786073629554356727840544938200503062287480085965672799187924674873769185208517731790560286493964377036347520872868478224154161970118637943491047210177345422111494531292422372217873969491571319034967304781408342158699355712539383073794572895348045757187487458513316157084741712561714210605552306543504455037888454688526123022411328172259478157959830681310626532316385153503228507889919386883668008126839380526539499069087218515125400625563682854305794064721137821338090251328401350942196746135602248756923983091920924725498959904489390754143589721538904015017214785423735414289477364864642866404038102207410696133748003088882690505187564937140094960042220539626052438660254947377141969112660961675712417728546346278759344654777052448111575408822701463681121721992855289633649216880572771836229882322100414800099865635740340959445806897818746215193152870857229667517060879630530801413700023839481924217415260608383047855439958823910181702417484868826144692770611536885052185409105850795137023179446295362169198345629596461605159934720083537976992443966178998711551077169665844060987285774032850236166262229531951422364096490286882692425881975805446397517994368567349152662219253939596820961412464884962798921908723996696007523197712986757541009725407775252124010194932562303987236182721905650959956647230708885327750207052829489774605918994454543384213787229968586117410333440896819110277948660931185675749595356809097824169233319059677055301694060811465147320)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [576414167305527414603870466802521090,576414167304315092601760240004043781,233317493078816332526742552324512936804868554555944898791445811426500348547610546803176169188627493,37078542594655460998596040481576115,244597423605448176703030321461914473653,2103130919560393635266055643097982508784583361950048252957082779751619,38772063346358718426553508267587662937786901140694474375714804671777750891094853362466654526800494979936795520720504862476042579219733,1880715395285499048093025802661211298766702200702757380455697266114802676944420570152368668781086709038,4732917888959660428536954827876870065104760200802164086153046687142983181873333791802031075301339480693476642146217164370471294259,20589403073717081877777411223395738534392073087346185527,8536047980341835442569942330,113045989613383809701214,256729848579200497320185509484907028612702603546408002079560930664,11716461125608820348469258840082961680500476563276006062661197523617952353204080125838396818890653985092682645488753007335700897186630155596553456030392096219,11718169387268029310373944723067586323262349327827879036944119118381679110419828408874808066885693521779829457672186850885394488705679399226680099362459686378,20970677400342281457996290083576954264729611686564183398772735817507327876181635658850132379716069360484352653533757411697006510933911315668440575]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 408412314481053601449737021106243870488720557139310603426125196183197858376292376454045311554937895929868148373468680402028874534758472119043735456432071407823156177856629720862195825561989387341211223558152966145838437460400840753049472017942763356136810890672686636449320824579925405092971394666241903957217897271521300723375770381206568925227838564119223359654464744871586621407275178763235968605087607821859915613721804821854609384661316768827547349274032725446089111639092859900876336833159836249286894841345177340099170742120246935502049017165632987236549220397768216637575558214773807420794333181983741505849297833370192161671094752504990048547508308723180161302093666521774978351327234292294331049901298406826454027097940383535395022911561484773515344657462873591992883899764625420490056542069724872991796667344001300711492402544152937619886832672903367405007695302216020341336625096482470299455679058673205341773976203258973045041239957249298863957445273646048484615376916161825816613443479639361326415153706400034465300783519342238543228676403872839148790554376057446696610378500579519906622160431828485626945862448832860233910456692141171225304844038483338297778088491170903948234293248178813775311412083157810635302602763443213637139347056555872949185125143304230792970527917015707229858469931741018803262027353859494766049635907031233292215435683917797325527779596032084266808416642191757705096250906046798890468794300399017365102151625324686262916635062422758241263214666645538554708838707254755668727629129689930211173733956128095553108159091026690387061152043158463618896390762910569102328387224162158932650471221097861388079197363588228919251597870423783554725281065901952773532903538340977352716801615126096062914156126208266758552380883285696691288015115476054055511452959471803106348907588465373243217731494379331502626378748981574235112110984301958933522582987872005065020965606059415414596668760429063652003781169166852190887597326928118901741323767430179141727792265140834962107828212851087901070482071245678334497119455161635692379443783214685611340906306970239838929169367122686861092193269786422684114357448770419589400624258931613697468068535388923187835553215065310368524382048318066818351677639678519222223955495666475487084685748904490352009923658255735906731951312687710648880393291528183869606002375071134953816250707886440455241949570251863549746257927290700184064135545388067487432543978730378372307991440722642438135283572272926940131037397827785597042267472758649118899312034673586664113309762951757250402566405683159123808856850417365602047659246158721513376043329510334264089869219400676079315023867527250499870845074344900891328796566496701254678424784578960485808426750589268680932622594594764604062239637153561650397178990039272685)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2103130919560393635264228632110714803115582177883117679295229105116990,199394179373058743697148950166381139777,37647479032781479444186179152360391858075730589872945993434182281896959351010552691920048762049797127108059253472705733938800347944877,212692057474055513679038393552328464304,2480544850159126729281584974517206293915761373353910,95772901942581974054446920338148207878237314476723148004696753439610869,37713242900344625543496694380107013191538687]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 375939151225712822315771870379511607394922691565632453764470586653259276723386238547825142865673309270948276801748718788072440228903637768478899751770403993163806558409004241600790666691202233510902785090138911709110282715165362350668937060545481728854433908691711697590211686414274247803298328634721809613904787083922582591180598666118429910448826248915859180874633240244216365906797984360385555842141722432550514920605659011650876360269293378977475546468092331533565030644262368777823853826745789892885928482925880477904862072848559131015084556520794238134705948925299912462376074486981165809381859688090868382953610134860670032642678804484343707110234838223879644692527652035767839339912274805225352376882828999496921585409840855818835170175010910215180828652903551864501114669447337104635585487164700165642902384676727494099811127520223677296591978467364505891557567682245017256193372851893364930694251676188637426546702728669433142279619244196812855715378319701572921260905085848744166528257210478969270668203359181218401257970331146852859398256026747925510381349730473173330330134803926203058176844547666526299719403206149622736413779927173328054948518870666789475827933793801158638642870341434969227948065583302721462041063578650336181253231565928221840361354983030286338864262151546988887986108842513688490140733744053977920038177767648044570722598967235771853394167954145024824901006095505730662062581280637984724329781912963105533912142944471254527976371323499201688392818821269716741629397666420661957360704643147763417504950416548866140268798478187425625682825693743148000508821504504186417145750141359983832793710617906867055579073910262945221490272323407056438183110290810249834669498832551085304862033935280218946064281778704835584440094810665011776613498276904730742923630643721126516701249505806826465168433709079162092861662344224943450007714664676155704507814572124082950093672262673250698231306026806675854509529911945267540896852166365727611239055337796782840580815744117571272324893745395554894315130760716855314405787691539683913806652393568414741506042693444502786916743033224070824186527312297480364980238825580605180371713519474187022558044291306357281005768562878624476018664377066417043579144479337871919973194180793583033766879139188686963588900270325249664100235731470192509501887953894416935846445729689283013836848997875147576462086478702736822733798690278132256404757811040238815954446471173395099475698192103618347943687435606007252240781004276873751092877823449146398498529112240082502236483978614450539094998180359691789574365981752487208370768061797665986933268121484633909676313420811399937552294500707329098654417603153388788177716633236708316556406702273988548)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37647479032781479430638132014149775064367673635342596594510248517110321402619353252427416197715475217859853326705389268512688377534520,20317618562014711999770019211900558472001720136329435196,20314023268031528474966372540126025303929764464998586430,2462637217579070673532466121834607141672351533471826,10892345059183294422307429942486834045398623850811633410758470907467867,148458739804,1393964740100260887103775631151765384992873,69927305056287634861903425378501,14928779943713052,122296565148254542109,237122216172110491909292878026145378800669956586114661947648416627066825531345749221153189411264817,125106908229814884663,2644001058987563848840963396642299106055861458604781463894060691467656036967365502761513391709354350802342635802891713330256204530519772338545,3446508917973028628174847730805426403772991310057329874536338220964562959920537046139504812081841949089595424060431531409738784230283177939428845873565003782652,135573838334,84776730019711454914702035512877163176652828842495]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 259762519126846421973469619254300360145249070031738364054607418853947095501336031919665001497492069391527510313265907651947531342246214878446105108869230817441201047916662771778334245487212105307644219547285744910179865336415142875354353027556955208750975340030110490255070992368019639640084585583998956696552422260745150450473779148320849881337676522280178786710286096492200439652572298484527143702927693395048966394121988776547759357442493408348395402122262300310529446535648605271000251961153162829964918804844920987953572878889608867956592628847848121233458965916170394468609193419105137630423399396023243529195490593484651350650724456120245716734213553678654007933495694395000891276537354207526349768214709284512060794882447498155825285072836149401255802079228901023951786261407613625560640573915278098409367621083081467436130124987192796382497472499863023798084652710981684992924392194598957675068977891295956241002147046333513699133802666781434494802349466280487597977798386540315624240448490756060839327338484039208427153319757969970371824984688951797349184143412401636942662984553973871759689087088037328515384314345527969270273726126129918842934735793025769375916520647710634605922753703739264857001490122591324683261496152250460935099861185207447744297273403480488322406657054231117996894653110374412334165301415216931770562286194705033455172932021594561268880310212475193594865025755221781650681941901825026752678863063356083348594385652719218115717651774183688093752910061815324728871486523968684094789189479261068994093217386714936172494956922806323141828122315962042561083277112120703860957846724385060249497514313059523068466437648286288480491555789154303140648914881737021849228856246971552551791803732389642235763916526704458538026392659528158467467803640551902362988110000745432924260100366981550282184133839406347464945696911473466384462467020362881841780300714289075448160940418002552826145549594930502774774091803379779406599596866106241248064359189694184248531024236622100141519672574836726338407191711997083245021103031809038561371421113569041251222364529732987412317126953442043214929914962623281260631724446047543487693205963301535328151766249009858793194787455623054702199452007295496259697142557040226343088479845284064792730239907358181055599245576921821658214257861345302556969188658882960207397323196459758243389479235062368691445402814955412508952160944884462725642446863126994982821801003088482131377638329355945560541512621351292327182924237200255034641335150259203781434506059491850204651715715939202488880214283326443149735804755789364827008304042084971965276267699914360300396537495261900483803795474358173634970130926659350452823791553431960855359585393450439788785172522113572244840543113758637095880081923659546401728611295385131886317385)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69451935860136988395560926026253,127161046494980151823,4691412762077711676392349616762386487825,1051739115552189626391102,8615850366254026133736364609,129132436144,281815889340090136763656805543084038833,8398524109233535368553405106,8345329897430965788102204083,126372767029025151668,299636857867927768857386082856496904557421501109,27585295333006009325259093646645942,1392033866180749577619225436033344370532564088906849038145712332744992642991695947282834556986101727133444292654290963345800052185952,4692738435204877347167925724912043531110,1051738754028333201693552,128386126751916301171,578199019349436439635096395136179070,8451413137669663191098039176,317868026442227291472801830443316610998110854035,1041729071504341245631384,121503834854666345370,126764681347112180635,123918058929422539677,8316000164181164038084303774,8451413137669733559842216863,2603972876948478525307845899362831593364893601700789,3367337155829698736964179205046,68800059097207241285037682957240,4736606528769869814110629977566932474816,303082807363423605350829432214898613186,291116347530664348959679488703600466883,69235813985132034476676201388997,6964473950859601505608801407521836975042531558625231903690,174754145169871442192385701947605523456151750580717805247437,8533844405090736984523905998,212692056859963508242591602950808804303,6384935971316192303384094353772980229711724730900900876240447288646810919345119,1870148246496,41945271053836209382297112546188258,15122317612915683,69235813985132070505473220352997,69907439983678096490954147077095,41181612924049134208543460157961621462575860417685466133175278,271180767299596173564473761249782143984,70581075010332608579074835454964,15554643396053554296391171068188256803795279601508039354519291505607963470104833591096144223169812468177918,303082239238068793266389524919611563007]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3980316281483309433308493517747166382126729667369096789892694293933814996515313608263312548479288277961052852777373052635046008674252736895556777121297911998361165016803744533307345186544924557992648239985087648813870717500527676685714129063533855692358586606100245809413450534728781787654766140779997600339714855780252545382632487903068946775501429711654297609623959254377294329528557066664697094032342721214494839302048230671116424312960363111976273691259077832169815757622039450648370955553906126960095863847006971677999044217884656902384660944048618614089940942553184094833595810274557473661230232411577651095122418619622588403947373990489771346892561106782603218558791374593659642127862542043522939918675497563039486405057061118486460859920110908651648030956363170219597780329003594260563621374485142558594027867557559400644390055762613440295103800504038454352034325763963166158813068226898897371341319414975042613227949052419499146497558392420198051394511444059157337477429297249503278145266872674245001897773653590791291203862107665125236598953161213233404174189079960082572591267486973901131215794139390398231924786197170171596047251891330989751062326790578648700913714099870456242888488640534961057968100869192974292931660004738309861351255819213089274125556770341301912130966194754475690730821393396895914755049123958950875519514714110877738931173224734047466219939427710284986427262126766681961098957831191863770643237132990059978538256280749913759364299805310040483807692638129609641794584011710633965575691958394937728595674930728359104263660307625754768504208865209739423360833396975831082365063768023479005919643758878073859226314511464889637841374979337572624063667228536049548385196375725428182631065466530886552350134199751570950563098656285303134527502166428897400406437593766818930609516250126443647931416794077714161426598976707134854754998285129235094961835396466934231557173754958367967620116036632179755860141498352175728887662699151175732161185135676043876747466832963430494946653019494846600214707192658227561531027766433618505027470492757684959431209632990811982822485285204678966023053530433470427091327356327045199871695469040507373141512871752724597811325479176635969459914996886287872713572201410123933094255949470927361602121587289975112687269860907487204665341447391044471465365979486453135169440457723137007871002592607748692515653076686389675103906206015601916575155152487913736197481402857072751780143146199861222840449025039403812226938928763631058458795362493611661572086976641186830347568079542837859854771311922501260346207839029275904907041652312351883745821637287417564086880286790140312682428029637405806716721996800019871540880629553873400644356417419089718732020324304591337008916658758260611262443061992321285467949376096848940267745469413453981413114532442772319901475425134528260794250278198598535945918676544642040166909064105337587161121320283523689272446006)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [576414167304310370235277370358832259,572682221933314116438563186411674832,308362720816277404065128244721921957043902879835686578105734672283135783962027045100418634457247850357644528278332162457037872845006413009,15623750214065407,11403541431752700539856694772113595246189997536154679957458498763342514626112696162459071995561961101944991444142977804363185941580455237,69235813991036703948119510981965,21169450774641731237179278720578481113264508390398049615486825435401459259595977647609789226385067567114671270224793394574495369208800720990608830,4736615763168766612058005986942802566592,4692738435204877347167925724912848838082,578199039156478248738720929056660936,4736606366510592998621644159235837238732,38052217102712429733446032191790541,135576198606,141476011471,26774078166140795978310241201790427,11715123535772286961228306791552333073735334781301941240490601122149177856587869282720100871309849685188729304270896161328426582339223763125648309100203843055,39271218352065185463746640830271650642705731755178110550368676734253488322696946678984206726037625633862583222684933528841717719375359]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 46344291097300802432681530232232294829042861139515014889923020528234177964736010074101834678634416949762743939930740734417336276508692797355624586761557519952829952186408832086800912803896840004568824785070677394105063258723237039451775098997815554888606975246077779280517178825811313128959775046434815312773134309647471296533620622264630225028119238847980489171499431035646971625543857706645686942221151925007170504936028783288423678303839907444808979433979466833811418567744268089016577046511619261338262017177381797041966457768790567812369347122413971581207186827573104433950890323136535332893146021810374138649967300105988629842350520998191864710438652424279256196697374170838227815037700447675245109527470645085596159353702347028813405416089310092008879017447612796918028766816647457520217842309480824138445982098138895492377422403315257445310435180963653970551971220769108069000296862186946393346015947170067274697598577131584441131678234643360346595502567570504883687550029598125106263960733518326826344632877540133510251041309707540454803756157178332791989362421211310681638292113070027959668078656053106684378156905339073283183056202049795185773407773602249395498743056241467155966348008370251733413086586164742195351069636069551578249265927132108169975538102809880222554988151239061580532882366692894244802511030551198499498513340299041780546895420581854009290074262890945627555932499461204221620392643799153617979986743710560265692505034583726042842722219823168099006195995727700404944809968812595165071183421811609749042045114772112221888912860728455194672367897466023442780875773180498284232996679008432488715190154346158134957283941732262926518724673404452354228032378831522134162060482430186904297423185785321900867340625630864337764731794348950199699987860270908484087097310524319050006987849003931312828582733470513774105919529502166537114706576672809974548545389836917185645309181121520686343253714844534659060352671376634214121860173283615773340526758581213900759725551842772933029799520327278823448625223050307501827117785988100144154115267048280178771290190870482609260507478380822494948518406287789855461225261411245452478158514791054583014369384291989149312551472900785318395702574626221003818541307305504275863149829521279824745712005608016527129965149478778336256951840086001139848032452866115182279438417778349839316854573388200108823378773220729721159044107862165758286099906933614210873465775962508927793282514036895932478985361983355527566387611271954226567218363520005107255998369320340922810357624451420286269874438468267478371052710429692309992251791794732440043383403122545625354875889025503572300603689638076001199388413754776127530861313716228565341813017487576266564212734200060373106171814368405576131130331056361385484209356586487769133442193886608903637825)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [69235815202176403069772645080602,69235818830280045900932190641693,147387620911,43893531317140859200334999466352236,303082401606292808860307489078749961838,15623756119842415,11403541431752700570127286633830643024692199865354363444255787639210561668773936965276740723050775881556010291952618722462951904263642736,4179563652427549416711757438577,129132830322,679528484558416112003433817416777509577858674813738615,334986226591506927531424716490396049018,249914985150582943811691784691282255501,1038482426519775446146740,1798197321410,576495316749756603471949587488775895,37484250259842012524943799266418436,1845984665350,1038482372476579113148167,1845986107144,1857798709004,271180767448148981820602349381258845969,117432079554097225491,271180036934751020713509114522490380054,244597423456874819511891398246761242391,1031694024579704590016282,2308641085631612934034811810755975228694302,36843219267795362675362925625846749074661166,87698662417539290579647238662725874018695396106037,212692057483966287548131021742082006845,8451637450077511537241464641,14836409692430146,64551321932034152465048713404239,4991683760158820886944415489872,6385568164164132403720240246891864717219396118666950644685402773321000813698937,528966688544052990357204779376156542,2463369707861312110425965776609494076140656009518975,528804429267223776993690056063557508,2463367968397736124991567964250965247118198108692359,536268356001367591709825789839122316,14183886561091470,528966688544052990357134410631978902,128386078372599275416,8156659550091542019687161765,302666563282272467906714904469097211953542176683,304629028859743162743170047677090267766068453293,305610261648478510161397619281086795672331591598,307572727225949204997852762489079851484857868208,15276268031680436,8318655609919902329097789373,8238866505825336803567181760,14735224557117379,14227716433977284,124314375698778890183,559878120757249813249022404493909967,2480178047126387023455218945900208417988051520823268,4338039321449963725856814866405,274454940333379726998609900,37971137029051781328765050830299117,3169280043743052467044669726704,27585275527173273435002816290234355,123918058931033350133,4912455596463784758257938604022,303467979844908465599127547,69235813991036703948121926901756,165314110323284307486723002315347092219219832030778296999933,8451637449356935600889208830,150883199098559647361244460374883934207]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5189258439551275275412923941900510038415008117640178207091286713949250641469775604410127966839675707434421512980198293177574790396206991602309947778609147748368310858342923851566589639433598497297411998549414144321217153689938906520518342040693348336926335980464711116992808684229894750924947960728493530139872376401513911102899314976392842738735002024054096937111713320269830870716963467608186159644900972585475823315051611906376745661546300126153522761695093530061531060443927370225406897588183799162287058573515786168066673097096528864754496460909509057040464464138945361988853189828672305156112563778940293150985264116007759987958592844658878211020793082155302549822671947753750369533128988795499711616958039695506689916221801897100007913864914013476142109653199076027284464838082575592489794968860377898786460592141896342207995180995118933639548940581375623899164413910519036768620865569253568609921577146782830833860393108777770260325344425278964591669625271664175540599686424894191877702746376420919129790133953770019814737291489736854227139788189905080173051002165460797477702175548636455010091345622222209977843126571852733013992623923745534830087972334163992135987996685275266944038369153304071921477570274657075469592873429493099805058156544215234026485246088539866918380592028544160617789207705662441406020208522179680930130636964552900527278484391425547694429465006050694527416363948759867535198063003719468999715577185894257368993121821551213195490254645501670227642597857864791190703848544097267209215368406050408121680926764969939863866605263981293628633290162068463470838638631651156701206137642882513276605965002073294908339604949928438174135186012109348064388859092152948105537845616190348695395390910412550751160577143839528034701372180638409591954601459028976993401359012663407398807364969133325042054001348868147725832593643329807790920772442576318591985149677966585727340492270225814652399715120935088208906331324348290806165618160712807266356281630626200069970812126090033973176653356927524502457412425303906802617612826292571431069171467212392891505901094904676914318274649262400092835519291310477100895179839760852909795285082409753104246815099569404583379782542188276613324583600423703599958074203591916731638467419581310456564739747610960000893925555951200032073858710381900936272173662105531004996722238235509692598345153201361998020080091587290782526567237208314240257766052441699518985573062319859123769939501234996133856605577955964218568378924602486208173169972855499310142748444062709285435688575988739482177297536369127379156761117772997070185233429260290622950397540487536367665192961405102142252455948789784196623324039181039590640745809217131443472624529791406873569289472896221395042411103749371812243495538155054977067299710318687226633519440502897566717400497402510868389293107161611235284478465013013862773914583255581936200294216653219823675847669201525201766971599954831103058883187375886265955727125252988981896188817404973665016496655295506737929700969148816485776921754881577021974664838161680526056319806854235255235950080563955886829604305756057693063668)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [29857420400348812579478538015907840,30506536735829361033118351235915777,40891873363221060489675868710019075,37970849813664483375029323816411140,36997363477330665144080504037941253,36997413008230420575052420924678150,25962752096817538778953089885315080,3941811461496542637806823088137,25962742118342495460176383590801418,3307908780684086572792720859148,3307908778618033211142551576589,3644650234838908665829292253200,3248480404358026903089244676113,3644650234838872628229737816082,3644650234838908665822849802259,3307908780684086572791647117332,3723869935610413541557664489493,4991683760158784831759117459478,4991683760158820886948710457367,3723878398533908756920509669401,4516266421989107470946063884314,4516285765982812925730270486555,4753961791930654664802058641436,4753999269073784576075503771677,4753999269073820604872522735646,4753999269073820613670763241503,4991675297235325671585865277473,3723878398533872701730916671522,4575694797429831507103957065764,4575714142308998702820923482149,4753999269073820613668615757862,4753999269073820613670764814375,4912455596463820795857494089768,4912455596463820795851050590249,3367337155829644687171580993578,27585275498158020602459598824808491,82950254462697279297294167165133973337140950114348,10883961594388411895531333902915021234911191086,1762224021554,1774036623411,1810011365428,1810548301877,1834173505590,1881960849463,1894310387768,5486784809631421341623958741049,44785719597174923942692205560668218,44461201043516497215909049540091963,44786076203709068153779755927019580,42837340469862738669863241236422717,4736716620114328340358944851130610753598,352258076017783333585737262795894169663,578212002633638396551788109022765120,38803245693227757678421519636638503999545409,2874872264247390952104575085562689161175106,356253467677403672176368504069425143876,5397653126802873961831221796934,64551321932919595932099828457545,7883151592712914041070690380,139865989197,139866054734,346276550036751212157670131024632619088,2836760639152245844196677129530331121492050,42269433000960491897992718200414292,42269789607494636109080268566765654,138791067735,138791329880,41944914447302065171209562179838043,145237450844,43893293574614250444038526504083550,150606684255,150605373536,5556109451831402637018309697634,45515886342906384077954306606964836,142549753957,142551326822,43080907650892724086363831092519018,144160366699,43567764709544059176629656340799597,5437267208060006130627993772143,44542588175880964269109152603316337,5476881289317138299424765747315,148998234228,45029346254945352744076045538369654,140940976247,142013145208,142013276281,142014455930,142013210747,126332283006326481020,69235813992955435547764557422719,124314472455802134658,127989809983096889475,8615846824533484254498005124,118693294010553802885,119053577582696931463,123125280256248848521,36843219267795729181776880734129774940725389,20581011483265365818241010338130263375210319290977853583,554523564621893003380777224298438801,124710789224084611222,125539504332078915736,125539552713275220122,4586521565253371375722615702271308931229,127125013299914678431,127989761602974458016,118296880485785018530,119053577583770804388,119089610778836279462,120710959421247791271,7991968198422224904444125353,543652193074331871110774166021546155,36472992052585609469737219363277668569784495,3049092192575986951805936803254530429001905,2967424424514961720574726897470906058252468,2989202495997901782236382872346539223785655,3010980567480841843898038847222172389318842,3021869603222311874728866834659988972085437,219333248505396126329505793352906416319,2308641085631612934034369088898206199455936,7879798859867561728193732803,27422946905149826026989548906586310,281815159004980933183323050757386936519,281815159004980932740529128797250003144,281811264752620426047860531181550575817,34238985495089327422093531833016522,25962128096456232452716146101067980,25962752021863695240988312292729038,25962752021863695186934120842272976,25962752021862809743218582783795410,25962752021863695240988311486996692,26773998937976510772478590708949205,1393964742615279677956582763721224544428247,3005544026357473576047363135114132470997209,3049100169323353699370675084865398802063579,2983765954874533514385707160238499305464029,2967432401262328468139465179081774431314146,2836744687442572381413774947629590805651685,343620122504025238450773837215376679144,372868818605234967033006693439099183339,2880300830408452504737086897380857136718062,29856826167367814509814035403677936,212681753306747125441132805437084672243,271180767448147772599634829572731314420,528966688544052988321452403479159036,84776730019711454914702050021020106358311085154558,1327738125577743312779859290998268757343849352314044088030699780,5566508748943100929109324459474396632894875589267488350472,5566487796855628153285089416294073556915146980490028884236,7991961705168306560635379981,227086119329023653512808891022901596577868764444211141050299165698130995945759,2447661063330048512720323292452462393105861922890017,19721992341941682805469672339437155862404489917728137511,8533844406189608695457751340,8262787652649976369115898157,8262774666142148477591560494,3383846868002769154979769491789345500660137820256661285864217176547636,576495772311708179106422151288791349,6141343851360133896503157656727496664767694309008421528525393380199993721332026,294727497991595566068328188764628870408226054460,1807661689774316348168214275873845123883327,37970938956228087074861534895808834,1051738321682768973373771,38802234160703069720050854289918312078745944,8424816769656296485252342105,314843668570594936916512836485870082025596559712,764164739363531277520905588288938935679665382540893444676571198020451934567,8478009210553279853588750698,2554350861391875654152300898329884454935702467027312,64551321932034152465048713404787,8615847119681389467405230454,68344497162750221343874805244281,23684758059905810418489893410295223799673430394,7965372125988961606546858363,29856974733472189069246165476155773,317876058045839865010221306329915910777189343614,2496254565137026955555459479060087531204266778796415,2528404791258961304851631939311562766457294918099330,165332871432365451564684941305585397709162430101485902733707,528804350034225114711421344706306444,7965365632212632336587399568,20054209199227553594273880350515387361955861205444829588,1051739150345117590462870,65252272845513889497166174069146,8534839054684247048303485342,65252272841234244674155075641760,4379005904080484620377037738366309278113,7989543853420790799844024739,4736713131391332170481079675160967389604,294851344444254284824846961162718391932029084073,300738741176666369334212390786697559369607913899,11317825545709041448804864616639590988359678888223094439633221689774,68297809619693227407303596332217601510976638589758493641777592,70580908382810644895949970022843,169727544830055051460647041215066535220357011297858205360578,4722649634814009722271933780220228706756,40242836246231324307301269732041157,559878120758468183801602772959044043,1393962083591657975272665940582864705298893,366887455121130308600791643515655135695,212686864563100137711684613937781187024,559878120776602071095822210579636689,3644632099475280368362979762642,38944762012252738395126713922527700,3010980567156293577258751758876491555906006,8424816769656296485252342231,8478009210553350222332928474,93281828535586750171189678548685110963814028737007094283108870080537055,180786690887018713374651612783545033185,420274534271377243191186840304056909985976257128637519233164193709387279239615912976866,51297048954965043616548484523655236409438589189580443487691326381548813580027142632,35502558575447011871031264880881769170182635,4333295112612308055039073065625939190252,120674877847670694381,124710547331526500847,124710498953014878704,303747420935432045086235867252012622321,35498353562033210068550038496152346094150130,1041729107541934894621171,25962752021862366913267822138204661,7965372125466544049503445494,1048517509358860717892087,69909257002875335211928843461113,1327893502873184906148781245700821669083687278591882826380059131,162077407919496846952233910601652842746594961856949131518463]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 598391682713111435609222552293929693804209234732823020544319367501634043316716887200478165277790932189835830123024623174510060726731437935036136692513544278710260043439318296460329881420476798678895249355782604436500901040153679451327109000121549822336104960838756902696154801675669265000568883790553704534337550856800387761630084993887696966697092934583723339639136346263333959076386602622289401013746394421019848562619493353575031355872761550669296698265553537223317813364021818700195002217790599105465005670319654677236439379728454887485582849980242562365110709417364366154230591137343730254733971592450452485061542516646860414580039033103300325158708719747620064741022793858492041862974204346642931798534897752868468360452519860354944131476205026644869184897292197581650612096294753100405892142948512600849502753178244427854846036283452191393346888218334405329964794032592772404754123016792537901506416831478008654058132427114105979557295229437456099848131295002221513401316399930064983007032510675914496468275173317537620164445395543180280154051959284026663851525573592059194802004141326110921620090485198243254799980854404870772095594349117374864451826520341358708287455659405615360754600290447174890385314024761371007429758652363250040276235805502377110765529259391617898316882566832920767255404817553142519534490594234813905903480481577944707989227913366095024078899811535940007671473830891298578546843951691092300054939060252777632023670538116006735099146693513860789613333289585060204732086827257270646051080426536621765630384332623236240718306299353383643670797827634559083209338187959869923434985034139833185904260232023695357429713670256406039701492200645896293202014344771054539801041669164283734236942785589497783282533571138545481832289662725240059198445962108986957111373569255587292515412846892106100877275820948955559425151199119297622140326528753389565634292199752431897774161468683606204284273067219311905201639324890156584733781790714291815188099339989519967698387789038463470926983032894695452492224341517011353512502932097836459937988753411625650014222275005166881084426389258220280026096318864704349631147021362159483521122452402102838552180082120897373720623687806395350930367742595458885842406727229212057320265533269513797058471921069491563586665191954970761316253819216670537729678078357315922043149008584381061314514011924702366400622477715808802128418750094757159823848435655503396566372495323862020907199421400923294650066444626803724052968255784197804655829024416795225762235474612932166555747144613211703729702766968052163897984817211764807140888508452044046942948402857262149628750095590180541378840665179194463265267351304853828814630850194615360567653068942602133390460682812616681792713164483709180641376396245946724517856770379680314069457936105410743497991557443123562252279447598315487584373301603698224169795948071107235221171385284151377386104022752664076523389689329938331455853399725319385296344191100308374007292072785767987260806927743797454465425421353950970221813188039461377186110607548247038163994607293133671531840850448799177978750526462258877780470713432475697641268819567698581542965296753872555163230766764916882530732806085604233087053809192834574010522799253661630646439829054450802105094139089467861743651924619291168390767391649678925756588306729932882535621381764836200895775134964366029041991070531610657628898455150034370455693860913949446130904262227341739452728898639033787120367002887265918265939368843324638501910368241218306267792247846189013546998827356734995692325839303908451780459365997118857413325442221064665249464009717092219708202454054581171059485554688918393215153291271118002241520255100118375010288413234917096548533420950570618)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [576495772315336434556851234006442496,8507248038050211569595916803,38803245693227757678421519348375142499000837,8507248038050141200851739153,38803245693227757678420338756772017273741842,38803245693227757678420338630653635521323539,29856826167367962137818616701559316,162831233692358643883218695065281761889749250420021991825774297144929732290648504128368893491311934383901611894129669153576226118907571279051712733721,1051739150345126180397595,6447142319150858909399628435975629517950908339986335366589624984773392699859498,29856974723800044138110248872813099,694494991807790821156140226281227604784756183474119214,567244099596145945448374876422087220,10125600088190162515357003677597290469053801013,180786690887054981444622146221543825974,124710595710038123064,69909257002873137187027163325048,8533844848983537250784551545,19721992341941900602135886924655322919983420502758761082,2604337348567827428574917052485071349235388896387710,317875807621280274473383282847491917785927819906,36997363477330665144080502691766917,1354808666516445528244534307616977230412156633074309179174396564,21522520623581709029627196636444670371210343462894473991219004300374536090086823514282918531350046868795362598665509220972090926235293180672189111,1845983224506,8369173125208409307160060604,68560266232999867395110442214078,21268923138627950267276329494016416511377334763762229955,694494991450978897979650256016656112422382399378432770,1309861528508219086112880831505665932816460311896257952368141060,29039353690265400672568648303792317026510450238933232117378431659783934586014931877899677508421,4736716620045032713559460121333973001062,1392033866180749594858805674179383262386128026744638721312751642193964764015174071109901265791262159964433656944198149265609822675815,329669314529093158654852810641228866408,51297048954965043606675457179728000156508774094236340457794910302303618861877011310,4677450348870318467740678905837886710640,308768000409546273543840592496211931698878587764,30506011845625926320801134388355957,51303043912110558136314535890401183149545290489037310170398001776821727819984905079,4692071856823952525224060317288225383296,307787725939031870797081562267364207701066949506,5909982334062489086509234271563751934449764138634406273924,36467510310570391955236606095553901751280519,2529505155020585054826094090443733931412587174962146,1390610312423657809498199651643826621590589560635937984631841774,786392719772389540653177737731963502210454112433267392992389254477255045909366923602333238103299589059290305173054949842460176344546959247370080153025639767085261823]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 125131493167856105405443247911005622081778306755231135890374164413480375250978511453555968943228624520580526720102000416696008322392007939252857796405327645740124401379408082279488007942991810821278112157854565344113247731686591679180341803506456624542848559388460379451982963740955377781898500460118797510681695924490039425116717723428437377351310257803863650882212116452566177850549488013388331278097040589938449365533937942966494984551080467548360301520879385623896420729399041103911521229690795324703394721264350936491709546053538189598728281470346162549649341074974773394988091361573872020935897266821452072357604911998787105427674617115814500449380518410521609107084073227670872724452262784084878823872067256041338615917591898389329944793587194057114494187037789528617035139401044532426002242303569704245111191524071803885800117439608188322994096136742185715093626124549816658341230987998612379307979057074699050544617586376912990403352688334137134835090004593874577673498765471474664020958910091647625505194087446608195649898742204011626401757141471240266107274437656621947890278670972177262997924166014353945042598601702785468444682951315916670092882132496868374560424833304943356919936343023127806169662324224503731234169010542427512532909634584848812851236722191869030607715135583004372147533912254952115320090647290637109737581661285227525086809549593015981712382447512897378487128412428117853841869019002788786733315780552565365763217760694669980616151344793501759316719978908088522231371721143793519723428129732955100381519951104237606169784226149307675396537609978805225830611286173874198342665340722482811323082363274288946605002445102200711059648992827812419198418999053630132956152751547040373703620606207721674615874906808482597327534718801856734049871010333673843340550575500667824488609344890158940689635991955995917492260587003496621490567344539120415226248497782025413324741163965801628681895388585672994003391131716335098806720770930440357871289671090359441945817704074446957771427761150779854132611176395883670732440339974187963172238016017405231905814115582704734482229280858021747744941055348496853630456125964401418890782422126140767100667667390349792308858353517899337063144218425043538025508181866409331135086707360622392223620368495772781088430285926473050505964654782903164298469500233621571675187186275163407959004539159341693561515719290397504627607563916910261599955205470999888799377448487900229902692736144370180221577284962702569301696787168243035861818385613255979001164168957040019806807505200722267155206962956019888773414587624325423583557094816814146340615827217691490725714804580200490285566148985552675750711408964222941646622538480497156451597548879728956881964277484057884710697507193334395634449191226280108415602362082739362305077774534870491403783462533802748454321568579141250080980190679753578661663554590451152912987822196575005540458047620198)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [319035490701515105785146853529234711580,20721706229928632769135362788915068366131907546857350174,1048517508949825746871353,570911811031784087796875900380324922,2426374460642913637805263624568011788871128118336528417852137940301444117585547329305446020846913603952035378624924531280847617038794690241632,38803245692984348953718776664379711219475602,570911811031785120832558426624697491,38390554510805857813007251456447160808109926427549100810591023632650651433517355826542505658686470852525065460987495894711356132271252,118693197253530559637,2513356828768335429962288741936976262520860914099350,2967432401262328474184094277154920304845975,2459867189058455203321776482875071275960181437025478030479510010599447927690417051800554985456290262466333040862242609889725523032262815360157,721433390388487437318021761665497062310762222609245342,6261846796260351678350472271230950822370588494340960453448884943456086444319909,303082401695420864911396062368702244009,70581019603985004606720223257784,570977825789833797331625842996749530,8533845291507447745933616348,1457893160655861996616956475277748015069685383702682498192501383800286109746800262027953470610982942580172614998591349783142700009687823388707830076908843,70581019604872646338391249364269,38437452651101819090262131823972456899355975,751348133574294689969554751514665679442608265607685517,11403541431752700681083336082877496486469976787358779919360333424841407772009438196913904436568234745480047975884488227362271116667233713,21727341385343963118070043024909856698637637275990746945091921029726731088771575028582978276165113609697302197856664306854828896195150532350944737,2652552225724061126957263543011657264017898555948856134174890597588510300549191500953625969980432477886119437785883957179043421195697112851956,97862657978339609520149160464802249951570823956948495036126468870661645986340907041837703994495768976886368094661257053850661662630259469643173100290844632655359]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1145683553414570259201093211585379812267549990187049242397262611248730873831391121624340625276171219675237234569597295171909187944096507852224231383090536396218410624891453747038671063749190401098750870686870977270550478093388614188982053022476192280300955192793357568460370015192044557937343612585433286126200508603030830174357102821528701171243459135076605050604036041590128274242008102080625320870151649775580023849531422024398185436806513829893250555110493489956211223785684987492172584100609496380565304907166847275753774103397587263846795443042038936847918705857019967825591631287674779357784725371783678927368517388623464200510478718852968844859462621109843711361719779022213995225909257548750847568260612126509416859337188490272197850601374631861819016367853981676605540190664026704461483567455971167791413302911292898286260698606120608721909086598018395807152113192590621941184349342476050575808413879802676351597398399379858600608955864590700519876331945589519042624849508598639499771169461655047580637924339593028005215125218339747123700742050830786852623924690832801834512959193862733732879266523532775852907492734915668615961265841373207438108460385081199858352691333969334937699518493789062440791776385948103715034969789666334621556240464021201378852424319898307308514148184954980938554627017195340554948284519335746937613984010989064709305585547159679729623381041929640313810856744095821654257780834441638174664278131591439891689490646296876619859714049813922050155992903174148391832972157778119838106525322922010568050793622617390493610034914075212723579190668978457597573126536735001071565664722043260894188214245553428977226723085381390633279527819836562733157162305329313498095736718903067909045684596420590743086566920942252387903463220320481603213268472426529264383170076047007244505594202044072639404702251651814708626541262864192425859867373296361571182520605556671887608366392410114687360791372363883478761540113053250750737452557391299589006068228698203278439547022568931367502694518164788207949990374547472048836503202597783395251970608105764286566654756342022377841729236601404091769502523535722935282270138226091690245716875105846872008316545892686658890775027400191598354265387979149573215726035817222993953422989706074706784202063566237145047132934460193749479052624972920118819651385971553519651796368086000216978542582911814823694096123382249599950585446234681905357499089594429596683245321334870728919212324898087212401498175962145836848707966033877344770018076848654897113848949035220239031455500712884087700522855111654419465862817137427334241745836646215044008903268916807758812542634511793318867845039790298888888537424449201503850631147672867020589748036902111006350670303024226688980702636801741682902750684950331947984143258518904671980392307613354876995954895319508573343863648217844961749905288037368935749755787761804304061538394201855713323933684075045)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [68560266232999867324733376276058,169926009055267284528662802023850329018681895544510780563359460604805640663449931020031768554254188586754015902039167379943040603,2571157996416705850811686707949459252914671842666080,4736718648513749867438674265843366766178,69691377136631531492494957651558,68560266232999867324733376013927,6261846796260361551377816198467203752185683838443990349864964188650804594452076,1390563038001208061875342964171568098318275649685976319759853172,694494991450978897979650256016656112422419782773778037,721433389630262100567980574853282641040717931405911670,745380460180766595152641181136904411749173037332964990,169926009055267284528662802023850395772351835097066294143605526499750092355546568134184278091709564969733758683246441686362072711,20179921358421184814077945683694106730606387797474518664,35487464526778557556049258566178674091075209,4391781955743035540142223644954990847633,1048517509090578805073554,311810386104683416773501146569926058254933206681,4753999269073820604871717430939,8615847119681118952646289053,40242836246226749388602029670442655,3021869602897763608088399082635996689442467,8589250751613829999698683564,8615833542823565050775152317,1363646776549388195427888856467337332260987527578525466869475010,528867088849924242708718820557694678,123125231877737227991,764474913589430763401230256365795663228901132240706998726136040337178732276,8451637450077722649916712701,24309206231140994860516101056755233255442982659,69909260629505039908664060520197,2571094207769148073102869307113432574164809212798730,69907498015659915682935819315004,69235817621356081910089396627264,70580937397474190655024633325382,1427333270139088012409233251116060234999889925875507173237630795,70580937397621764607614309738321,29856974723800339592255804840257364,64551321932034152465048713406293,64551321932034152465048713406297,29856974723795912049418941108758365,2579199288339713026758921670122583612676315926243169,3169205088866370713557492836194,4511928703728337118676194852062971930479,40242836246231324739686424162871152,764385595246623754723450794851850952874133242105790383499455224462169974666,165332871423230798716973915653541896503562826987042165073806,52814865232723633691453368746891538875061896205023858251611554751611771659772602268,764472514154177387165928031578432470617906045575688021180484003800429995941,20179921358421184814077945683694101860107488392172906414,578199712603116866558250497722918831,6262539179777425496137615820505823034333397744597683528254338781239536796149689,68297883191452541133802219690258592717845600927767585813014458,1323317476668624621438913179591050172084419076749128488269752251,2575974360123417491648469734459055497959402535046523029066988927679563853795026182543244828790622674534222182287415551053376779949980847810540,436528571258314088394939976209927851549831804191636493594767255121175006840254247673451635768598650614620248285842134102064323781048780499272870378969287016601144722729809848319]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 98800497974413267590645872293340057114587477535519513215592756803889885988091548281139803959565614148382769928426582348269124469715783194098710702572052980160821353167736292096949139541094151455213623179154012796422495790505603555363601358667634029349950442907741385011161871064446965043848393122256663640598945578470181632611529000002223395847926221221144525271214910805639701369288851544191709295854481631455912340099784470575886397183079183816213825865209965974334516555356882082647886625716235474176113760967785501790731800769757332493563154965680982308032682809684940244646535166673855095292398445706415500274175872444339769157992841609099563404926347790643691199822786215524114509732887111250988399105764785878837637243165317351864088774495340011958925152313564617686590562625335973300544814078725538405009502454230656736124315721127089054179193531988271511824869098618477573448225830371436815201483661865482840202223171675069490808645485350141174317787853660676355841723202553925179150794265468660472693457941788636666543532251132950403982203237938594696480172349185660837414404450127722452416819440559343508439191157960502677555278680543785186970175118055891699442723920137679967372772725051910134605781801011415002174505932508798173687632250623450076142206910553239314716740819478927395845735579602616289321529969540529988865371876425956681560540479186693508473191035474790124270428357424733823608870353322593251005198094368149767508718747995738125478274776451437549311005461350616024560978146530253701698316758320292529066381180967575953999407667621450948142859338408413288204922338831456608739713677215648583107096372323914204981895147265861879167182995613689319560499947340714153467257001479129184462320252490735132423888167900061917241475456635971688213370903643474951007977662180717597119662099335883396822490383816267322394268484757282721955963425621569230827007287060367640037561219526249866441364705684718170744581152811814091972150465859993244314906129014469336074704045916425318435689297179259458065732410523436181572729022903634797570084837056192863928039015045052139337765127062625579193285021409709513692668273503147844795016629983512768379073242465215554641048066239017032072472192714021608237930600939091130355626654236822877529202368724560890130534173274448905459688751812281954506141223686195675470406186968494525535815467742754015697266757286463368005606895911829914549077012033243469737359288611205703427399156867030000915460783354921447463604821238599726636785471906076416452125785125871772382972352659695186792224660692179515638611637303715119613853177821096659085478667202539532827776043152579156253755728559530091082484072711133351672259527816072964551151233056583192862930729217864453667319495527273590365346972344307038514327310156050625949202760852157209412968046221781235508433247601567305331611161781548464571742362239633751875801849570349197877957098879283762800220632031121576000567528141222248465315406943058098563378394810417680664525883676770018614711204907775651500532913560545819937886308599591162500220392085381)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25962752021862662169265993644681236,4685670064870314475499016640790231581466854080400409504378775711646275886038820716390899371154376860159727660618237838405421607022,70581019603987148333339675502709,4736724327786591513478630894235364534390,8615837084598515163938793591,2497266305552106176286262426895249026196443083417723,4731700714089117065940997865744054764041368221904422197003763544748598502261126982429779830727911233180209307020757544405397776510,4762839094443012935946028884413630411101445396090771699556947641601204112651522192063529543296463581957670243471984244674961451137,64551312260037245448170477037705,8451637450077652281172535434,559878120757253355600389289494292622,4686188167727942224540816493176809113576165130894093474037497923879559506265947006708973045130046046572525691800183554190480615579,36150237397956239406466690341857168973120605856579884877295259782048996357036608190148781847533467393899319942598436897094685211863217,4331965884616523139166169258565658847426,93547211823567016050057733042921903520351226276038,8151539913789796376506345673,3644650234838350151290476472522,244591987919657471765626453498810247371,4736722380605930410362078749169836009677,334986226591504511008185324701949405402,1048517509090578806647003,281815158975264327168581900466495170782,11419337386788289903666587921644752634421618919,766338759793916995195297696270913834044454679795050728,4736724327756878534389499069343697643754,40242836246230734317731287641008410,1785882288252054406883970969004665204746559,24309140885626566414948164072607541318466513216,162077407919496757743802616433367504037268102279080517413206,162077407919496757743802616433367504037268102296672703457626,4671454717317448969627173001995222793598476952665108017734804996472608410153064977920989597756089930552829619343276617113939323227,39139175329457977965030068903173516058407990741280802071143944364756215161685182577440815883778428092975249217820868133163927028738397,296142744764057513217775127280493928227804003177102416914802768134545378156843894293698820894994164890823229029191144462170643072513321310,38644596311984993332054406986330245670999114992049223925338915156377113812430241348665876738140095716356941617536451868770263088867679,4414224618741787434802746827569468041909880781609072655063678392534090069556753594501507599628894341846543886801439223072598108512,1682912113276233708990597281426805106894562768775235290204447424066443034385112120307506974656610448731628294994013203400839112249175971131926881,36405323009815354373547002459653674112074213970389129816146031366544737473157476152223005362027901174608867617814121203942886897461602,3061197268318434872257745161568310531050334542226247907154584669376870481664238834804663376218595789321054540037003162967927437764963,3111105322812609539730156616882886037712190409583012605507653301827933665204740096019382915528470301726807581834308427260848972605796,4823762012526722246825437399201930356504374050799104156034904014182489945343515108026891520581042874473123996529881398782374029669,39017177862751398119011056529333241548448594750007164971095372958388009624921399091153231604568058125843744532696117824551498117392742,313496019307292214507434080675321741201175348673848012565323134096958166442757264396332206400385623797168655746030165388110444429056256359,4414224618741787434802746827569468108663550721161628168643924458429034521248850231615660109166349718229528465285924955895715965288,319665597566037973105195476717000394654481284540707901399768891222243285523140286955115575378726924159000822674413400833137372363436960105,791474924502134732480840986056342851899132515139136552563485992693949088811575433952027035431294322928407086129221543016941686524370807502746809536201459132627265914,39025604444950567947985304516929915,36997413008231601166673136989809023,4474470615513455531117085470846385548066249611616679642887488209861559874857303977846616416072421811112804999619212056713003903375,2627260817810473665184539274717130608231598619385864984021942691892431424624171400787236555140995506941802469562430725199958743836567426673042,314485755739819537819094849652880415728819661871599069838115638632528578517708842847392521757392557938706039700530176743987087281309723029,1392033866180789954828382159446409334116592322661469123987776838109637923333976850823998294751834900506127891645465304178871622543789,1392033866180749594858805674179381895321042088300632314375040701274567808315030910693830046389637400052537318457092946633057793845729,303082401695420864911396097557637736930,3564902617624379324861833107914085348426617610025591976062044704331333532964837256058861820940360609450328702995188988488256332177039692472671902379678414418768636212493253861288447]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6997910033155937448944843378432454411324053554157484958579514995141511365185681866860482351599974047459186222302211377031192360353040147970779243281862079424306780809998619944494659213593166473704139434943950186436156534154202683913865714267727078710959580613653404716803409171707596704482974503704583066611536186477727864489726551795779769313152440570671520842571158234580367005795593166334291340535664584377166773232744555783796059523249877436539851205414936134583541776568899203272095170215464693631129518702161342253452481218308890880470572701119682692953711873949555986468868589487225593109433815257527808637613918729489418741122703295191535037623998389666538234060070858995603061195425241474007580210562300925557873621369709745429257420270176889924726633592795455345775813646684332615665874605873180969489338113154411856069458237785333692066566362665460171447760598493931176588220361798246796468299294118163261906520537846212676745108737939588984404691450221771796707210470439182745424345823543298907105626056666512603281705213864873780036752451446282439955924904234274009726216810653687015281902581039712927648548877712285296982215206569692577975925256956160012411336567437430957026400088294170742419765180305813713604949561353927340044895410402367494616031409352934444587431281960542450722553193806713642270045088104041601477115030979500771889769947876147814573103071971443316726263351546368129512121229572352093820992968726732444578466073629245306750475475469665731764041428054517994795333481628256246874264789153914999914700108468327636152012346883228023645875545881452872677187816444454797626913028512905309923678802799968394182881136236817463315846599639168925099762423562729201916421208992207787072282995644068251644468997387346643242348899367039474162896474843982637956721618939148930645451881314275094788860509267062139069047779734194766529530719623171826532124542883201542810312785740484409798620894746168591644028183615081972097465649039977385205137352709939316416359709219257648771014782566103957673174248079865080069948918588475194006654899954226508087619667542857838897270753034755155245062882434892192327846279300084931326150209116226961324563813329503917874527950443604691717665198464698160581173465801508210897924015076191490929865134409440690793255295261547694823796614004580713238515944414516632137513380618497917828788022208614733274896182303089377539948198966809582982069980216865313702879428873490900359051616421879404164890214061851933423576374569198372447259784819194084028249374579785368120495351558229954571836885868925643515213926000479623448548213240155173832623309858115647621592639176310822459976789052801416830726202695109878085295968379233662742810393409834428216657885501760891047717587935569249968405042075345563904117802883360661951014830261195227591187760589625784527582890999110811139890599106734169294341449230968012803950807006037662429273055260667510390542041954727291578790574746511580522985106154003580172079799937146511422809163952669624794063057683414368089113786831122009442405300608246717083659532495896970084)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [281815159173340778526134768148231236275,25962752089563983969351706162408116,20742921027254307193440283450177042116538317327210788642988215405860063557550040407718721747345482005218258157952760484572024,3169280052007283877461758487418,571981209090614559997409435914931227706101028582348347955470949639263631979659753975784923581114744991674801181541835886144379,575617016918960927291644970109111468425157254338651894661536518013272863831459466377823464238533179058336552847679464356817788,313496024868200792926011734834665618822130579076760750410131035714509389611186712526291672595169547686470961183745929945611444587876952970,1038482426398829167848341,528804429267223776993679060410411926,165332871423230798716973915653541896503562953134011756686231,11403657885235349120180978991194015297027729154593462447597170922418698141609134730703062473712419056704368267732455367366227026895809432,3169281252668782003083959249817,91717301461705894771674126523603128642096358927258,4912455596463226243725028273051,29856974733472189069246165207657372,126764632968600562591,69017936546041208619382311562144,3347538578714851589891679169442,26773998929514030035090420015410084,2814936043553380802557475767675821804858278,3054541362014045234644208043032268173388712,691528879728139798983932195868521147050922,38268557044595090142035855025793704226983889319848739227464527099926831975322294798214262628216694023471658067604706679146017064070066,27585225975720745908779091045034932,176312422495169856369604751423982473961111597143962585806161336009718140526688989132064798643589444654392991988466018214148958281524718343898550873014,8533844848983805534306937784,323717199973947153065991320039919050872646067584300311384472641981446317789472863222874784118020787390478523130795774845515452993369123771,39143768241303865570744840652248183187886219544280243891105355390737204383901472386002644230435627426164604401400964184981838948838337,4823762012607420021147615442887457220159505801230720096163743105571989253109375566213128703726025849281540191550194273341438798791,4823762012526722246825437399201930356504374050799104156034904014182489945343473199467128819280506755115322385106406034430423575508,4823762012526722246825437399201930356504374050799104156034904014182490748910640897380272208010435103964344268963971636797326339033,38944762041267400895804369397394394,323752451696438205106115999997856246038851558445276639516409359458834211611947198428209396677342894450917916283547027517279320064332508126,40891863459700008282847316819094495,323717188881915690887317239714215947850848221290421064355204365645544903085867999040543976310152133697585366035301757416435589576805952486,6369132329543524399320001648939215254572878754952229975275102104232592529575106541188933318327835336179566398854897244797633272821798747624932748272,308777484752366908594428822798686477779825961969,11403613522520243187143225736567069007688474171600256434531968194745327409726051320196184379096457361355901080627195638228473162808536052,294816733640161526968879282057106862318121233397,294816733640161526968879282057106862318121233398,323717205519965445807767081541805956100922160383337941138608680303228150988165341567242575724197008397690847141389244026702840517214972920,39516259085523408792036328232799155589169758387625263749125914506895406499048018987913453471917118010895453660679501148409833030003706,319628721047598008170885843511347136022510077087992663014764693167599481345013763016017258712440974808676901898649470759631692133954595835,11169730536720703570017423310272659561133304253608100979001167817727]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 205651514500926412820543957248998673779828210621617356459262619775262297529040970609183333192385598757441161057302025502066351850418767310725395101930789694046273000395698937710352665260717996548164170498648678250759305472951926116288829514277348338486482610675380940398240595717897972264308780515131576544199861875224274929832589385735778781178170275523017831678207371990149721523752178014775667465890880268935329129604010342855325881880305527782153868361142616445574716671732701080631677731752278812122476746253372561788294740399076064339672440596793861122896985024797292761154471939852753185786152788870972404735071942650034829021417056863258677741166220521562393524727191416604833387074434571105649039127308852129961718528403803389986202979963735544575925007851077301858077713312097537404480727616192843050347007021522534082356117287081306646458437267296431761407141523351196860070725914668890307835046460332818556686131419531421598947270988504635396033887222587581788266839488178624517315304994959995326588497275021280311730704112623729618767915389353395403985843250495746004694930624521029399185729507362883405426957048459090719061276282711085284606364765292608011023906203149348269163884646635833879450612145356704556795797784676217095099421893285860051296531693761256241896228070108450702884185593412141016804238301537982960564670053245245072805047997847498281784354643660543014883318125481753716834507394798388093810266203438532825755239273502747766116943681996813579357274081661581956867434251244826076291000166264609498082930684222138010110440718590342392544404253384712711336743004585968898211525383656467833913755294862899741577132614840321941079774745673050370624482583061335776273228692913498525460391280197005964157701786664272944021279603165049247238157516190395330831624049281017428839019087707026480169164189583399783705136895691313589286183330566015182002524839698945354551564005069604066384794462742953913723972082241741794029366042383399968653312651288350420920689534715058356035458539321105657470318839356371578980733889746969402464114876050065010879675127051210665757176893437095347385513768989444378588675817000710001323389322750125261085812806622463826488840724573352168766791043390770678031239559067254752103258577008574003154627511483388430646912348669325927271879206558629115365350577584676572021663007284921208294387843216869927303340113402277067898795196631063801640530823069517075245899415162388152672795906998264393136654718008718566017950830454640705582284821935102686440067839987893733824264191765735346214529310212635660170881756184683302950894086122481066045217735137377045214249295670836630155294934832433505643014503396824605836211243995808078018557159190936978400938432073238528529854537779659422747896383357132010336521493154475124648113491129627601740814023449763928493666519272785321825392938949680605405347175377612411293286164665118618429758622372262752696318045526143982000762613207974221674485379128674983348952)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [21038361724870503410903034035570908135148093113617545587018139978275832552573970426178992547562337923814953001748662459588596173548511590600518659,4333295112612308055039073065625939192842,169926009055267282424221854985085953795170704658184157634473074759701669611721708141409880548514190121014263671981011611576019979,39027224729773675872055446382878928344897138982845579525759797503512892088873403139763320273617885483225207804478265173335211805617165,94163184648241646610095190994131940113785228235511991248129043760102918384602764505632386336682647004251034888365147642008873390802089389077,4777731363459225825809334582906923346973631682285254159075188521088405170834417067995152130040341959695786489102793324214626659350,19784816082781873857364925118647912934232802124405779479,1392044698161444144815453436421392288355785362866171202640216669604667590066817578638233913784872128914532328482662445840967567256605,4824311515542867532675926009340754409336551404769040766979099939434977312707131226395398466921556697192078366209934022256325930014,4824302178127308370414465813537028446445613828552893896506877543770744061725330013497638686123959236213679893984064168801389882403,4823787628687601260661256616459138438287487394057791574112816855264722346117576449653832004472283222828836650174404191244869807178,39516258408436893282571350380370230176599144701601930638074498015376566862983757701638694189430297350573722714392111839537632297200718,2967427747260402916223941404964564476472400,323717222155306524097842082724654525460759284513368491133200385935527350618799055066189892925467106971627697112653310579089698509809626195,323717188876499659274494785793745813100906141140373384848211650789827292651496647454393637051087990742923613200008323358604578292012002402,2967432401262328468137103725624361966480483,37646328268534197470704856251757218299669921727663463801290512005457965104958440380171183481129250728546549600584681736709043791178852,368942857983489192410021445626336354531844967574494682293038424652756299287409557791495571950605939855075321520942792963182931045,307408744990639420021305653367775283767465432627796530192274179865923913710310416099471212016538499164645932642918756063816356410867952742,374358228479818908932635535829740814890119258737338074041418267583644231529217420336495521962528087468546788729851784314411396199,38640094783359383344923019301861909202732082748013446892425765906497447932340346459988002443950202773021815258055688053261715841854568,375035149791860123497962297105166372434903545132693498009965747950005223059443403154620515714018355920230722130965408233314954345,1692056744103588592850883220029875341356600043607136983299317797809010450667360224924971186108679829091962333853525779673019250062602128668601450,37901430126504801426935638198968992213767148761471527456381441266403302929073283361078496126340867336174350006394757592291363099094123,368942857983489192410021445626336354531844967574494682293038424652756299287409557791495571950605939855075321520942792963182931052,39516258406618908645994885161406872589092440466086126199552221992915146626922275652943840411031839600856919171796365874342182397258861,308397479019809179554957092186827780868505668130310951568735175531270968470417719940455986452112357384103264383119673568350803075151277166,2526392148130276798914208497963180487237470957939787312121590626543429921507616753378831272133025626331286110219820545406776165016432581651567,2543510653764886932400426172286558770030567919266695027077340283714532338021263501269009723759436185827373189128691326429466807989384071195760,2651891211198645040152434361659851184800756150929048962082252003256473766504778698164831186730379583827542930098402097279567931651816891198679,323717188867022099627982710163556052832123553580206172129181152741268770325290167462923017585783982208770443826080879569774886395807116534,40242836246231324685605836648918264,21724396258546230699093711827785342425718244851417579578147960740396595364235501221213714330337639966371476965431883160083936460418641786497510811,323717837687976800853409023075181403781897857964827647822284931191749818695996402579639909283742893361965287761524350156410060856036011425,2651894345823747281283473694588329121745346102551410021984543270768870031429767518940943941930867762692729662600314948649641409138627952356817,21724294663936825564644492241970751296836637325742884509141492448584930577143384153031452521065590581202486011319117802714266535675013471876001246,4823784240775761210637186987893184770335908273483791382171568021439646564787896363558184650377579719288001806269442563000158498284,21724386955237829921061550765796400210336219606433086171276894311032119855539746806754765102850235420290612197419259571006745059292098096984600050,39516262470130190912673684922462715051900856355519549547971431431549479143961324295821056828423767947628941647818881068235649854844407,244588336937365129270285618398249790970,2651891211320655370430206955283772317186683102387770456738693593024470578409789453342030585293478010948584083885919817560072810467687726689791]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 5111213347380425059173665742767989227885894076318431928035916540685824635120932572660394686847815723098175942141964824982436917845789516328755706891995386580915254818753424290821068015364805261144863720815791387139807303686114545512256514140236304177743342190861677523815552842243225770572181774147324397275827301922494751853289372359512809742652046356718858810440226597190068993720353706249521725671285029242305154502368294970155807362618728904561092839787250314113797473207041679999051360819925621170817705134922838499686415983222597646887113413839290715027785413683280988381639452198540101758118433820737475898595898525590204111526446626853305344184199010363785352315780726129931796040716261157234558231328995067074134856925468750458991045767266756303294674760234641458577262322781921589601575553456337358770223253878087297603067650983836001251220394461136881723088224796414175700835549815475237322354419831451985344402644414859986765242228864890108454372296626055353595870969706841047300700656007087968054683401202578565990222074039416940319133197337871036649974955571712756667623421091854493120603231721068537304796604003883947946192209737952308448460039445993577860511026151178855720985384858384528195491246214026186232107799629570887856689673055556147310804279616652149144693429196640156145867561224008737884735149946882107996632335808913420678862183801260321082755213348570670015820674163273433989241426741949245384472018268935803282298904376387040302742702174764657954813918090448057541670234534784540747191043469480808446396749537187820386290691773909120454765442095430377604647801457991504649964700445142197267717276303720473027391501023728411419907246007187431687940937623411786525736208534572929557016762203389732775877692851324779633736232505177825791517572862505759263847284621710581722684532924477217879586704827046577691877373790410100302108259428682278108990849321660463070710571020363966908002461894037335236370579936002675221852767870247280905056069028693653663964689702161561704371669203984778823742249544207762938952797377449356931317430885132298496535938535569606512529605961923856673168183294777982881784771511346449033536683124628117474057024518294130899229487476116794530369312174190874391041886169522038858792303615505540109957860492071993630537547561234281973008760445799201974671998850196321647034910276986771194782693970598437553386853903145093570494809522427914112235756374714882809973637489875035260250392679103230732074770154510270628764152483734369064353389543256386313319509223662615652261495343344058152439008969138739901727912548785592099665251976543690500884659482493507419074813253598771007307939993368950668006473431905208171158708528027919223579953932033921569457929369799243948176971355761848752056123383458056985953695628978939316435455813466521046666503386460489519113497338235236717007743938577848778322051317253503316463310077719080117059969476080934044091188477704120891378013398464817980373773792)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [588838136294765899270683276269766889221725347997937519047229493918760979656185693294327248447327484755288377088179931522903828,2706087566719680980634855198963308071857941,329669314529127012267150881179784621846,169926009055267282424221854984539107731025890123416908258701263374753407956070469004140985363301841376831231871583470024466214680,38268557044347194153739511801186735986471600179913087471352921642695088677094392626500645873532248069556764835786859974636633304706850,313496035959558473909417215493380892336574078748672530915900224377250410999068473657097372000343172857914997779507817056696580976851136299,313496052594899552058272960836389497940823733629750739674273510361275593158236510359177318344228159433959587983349937526201381775952949037,4671454717327538348845155249168302732723584006337046810467885942711802817028121098720482108225061082523901407471303414229508402990,4671454717478842052639310049343454246708135483348553009266473257916724263700424670323031396972891864942659483532000865712286576431,38268557045999834075715133298566524256553527779484099178763624690906710668695224008427740136287091742538326793106333065965491288387381,4391782442520866027782313832883161247543,35498353562520027586880086589658481832341304,20836439647783380589575019164625279082748733983697142333724418468312430893557506116455464400047119199744786732452650408518476226036418472996613946,39516260439448906958955942571021234875600849656169182267896567419827655149922257315586688378242495172232873507701434721860552101048123,38803245693227757678422256947869334532697952,169927744347383813860729023682981957450922267952463961356836124098578352166057057468692254989038222388950299069341445530560081853,1392033866180749577619225436049022857200927433612631830744445649902997057850775021646231702247001545832149056105194081111088587452359,3005544026357473582090368649492814261759949,366887698549769656111057310339451105231,373681307167777694367308774554315290720132408606202687495084946116535030666249599341070058633562941239046070651246754504290447327,69691372300930018442830211559392,8589247504806682855256207329,39394261618982092938214878008696859906218555156308727819818413405348358224990899496881568133140988197407653499189602490509768121233378,69691377136633296910143003406307,69691375925493147428529279971300,38313243082525698025324901408893797280100325,38313243082525767351176027209803820805763046,11539962343646340625543556831699903780032312388462310697330803499220542175317688047276525090564910846910104248969217163062645593791901671,1425322149944022248945698095590302110761477262040394430304545956825555031294124214430575221935126677361561058238546137845133931032552,975640957345266723129153587127929756158202944285889767892719083825194283062676930813697463543900130082034303117623881181542044937288588189609961,322717791182703040641972812083751845050185019932720355255343795023431737408739803916995902051678080683740289777524285610781294643447443434,93417811408918122822506043573154572256788459816179138211500021873827217050542906754073188784546322434961812574670549335406343913087919304687,11909249106476740740526177412271176674246507172680423113774488398063323034581398173618496343833216012524969641132671715574140715748243250189709497827883855864,157799368643315283392933417504939150737346490844915970683587374680989999556434237970857620216448140687690682597294781028178652364437041819641,1398309820068704908838176894029119408239610759450920519583822130390649121577154148883098055348477136128157060704830065011373058577278881626780640114487295]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 25236768207430610046251023274114607238771184195840542412894561779798327214122561634043616771968582636345159050962052101039632320624143316357989169548775277204315646098054665617737490117763253456046971603260467759808500407670171497246111874698885766053257305200698966902470478368492742823569223189090862464425289870790656270574102783701120442923552088048364945131129480981815123014115195721301661942173097698213156122789670480103882819872341413463374996949337951613869787039588760285326599845492278107219679143049093690479208590935796135234817428921841243840163511786521460283412889684783389161513170642280986835078276255355265003329828285215477485369487059847502272694931664301498992889025371711650888486834883269824758257272782092820568239279803929466093975149611186220708498325671639047272307161437381618571353973851661499150704924918838549397166720382293219320137528345956513871609859723807221919981166751438019223950219171601623978827496767258098657196530903167972054147490787632526518133496907820224080408364393437881948861381250290414035768733665564997466935105803273936199364443605014319753205414402895892628748925518024667423106477977666837986883423875280799582361191424472401913716220478165607801345698693838002999772103128415844482715490198231291769109585644034637951586597179856859162294351161863871339714998632680090867374699268467105599274956394410649970182691368616676262971185770799344220330683232967365089685666779180261078697826624145831660348195293318600156137314429845628351954486963695919438183371025232332123972949014089510279327829865745151381450202781512452984893174344894056769872400955630099078372202359682553581865989349025264456330264875017070981845639561832554657732248202053593329291506925755652290297902432449542886453218229507601883205519571056356142501261953164296846205589988019023680024723597366716855999725405464310246736778107798211890092940378345651405097809470621306128369549869374406493245966939328742162731703399873923346432254617669028463440891032297764317775081384447253768760513712054591393346725817461912166145819523150450359486285964452080866396797951587169984792544884850779761313119777817485506832674764129795575113936559713744210399799975676232611975071131001370879963439376042512599345945951365854935983847173075714450838065224337544379022182872243529215848186437239433201043670516639093218114151093653110394905415831239611375465771892436227429531597089597046672759003358365297492312629898204240319336891862728623580443895359847551617788946228693722483843369826043759827782685636063311964101205528495610460791434072818552056943315749196120929422816527431258293173850735396589205238460592779648745211359539853164794128720879383075140196560253909161554312335300976575046574694872143963829310156947366762181980401562238768460263944508079371686785817179867280597126469108420740487267646112236805351295201504917663938860319001340275799249375529665304719085192218141876499007713422)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20742921027254306936550519407525999206318370008656856875783885267705981507083736073507810934755909514833236526351269526351933,4671454717327538348845155249168302732723584006337046810467885942711802817028121098720482108225061082523901407471303414229508403461,169926009055267282424221854984539107731025890123416908258701263391209257537779012650937552703611200021202283566233221530711601422,38268559077094540272145656188156847209054452972250064809069851608551075561409725785218699895495632362089047462768803114537513730027794,4671454717398146743949094155916706772583041362275749703240560023140766158808529432135005109640715447652655176299628891588138217747,316585083884871457014467470298655008338778447728461863662669030161698332852393746709560283840719660352900622768905780657211487727900537128,93417811408918122822506043572102406827235451213998723167302941920726766372613488802347090193595008694732912593712020732390699023943606579541,20742921027254307046656372026812465373445780027877224432008056099090071638344354686955657677682454288737070758904716545077596,39022723201065403600989025449484744581272146424729365895857588318833584659350371367322664653303503329681642376522139314285829653901666,4671454717327538348845155249168302732723584006337046810467885942711802817028121098720482108225061082523901407471303414229508403555,11988294963768800575491458296342528166639641108626773807728701561842540183125845734210001172848974525850416203047251051725768346595368283320889749869,36654863282286227710909059736226551098537429162358418540661998756988668442598670121979041749500431183087324058323543662080455402959214,765278711061857262161969508942662916728712816345077540186545700088598307206932127527542733945916338246940985153267861673019750063148891975561583,765278711061857262161969508942662916728712816345077540186546003771424945240714809018497919553378741939868645393581612529489586283923431877620080,765278711061857262161969508942662916728712816345077540186546003771424945461624612009130262030880263562907499133364373927787037194086414259695985,765278711061857262161969508942662916728712816345077540186545700214593671560080369891433986490117409935231468477199044507203691639076412798906738,765278711061857262161969508942662916728712816345077540186545700177526631741244898671823046399812521295635694236402388166462695202537560793526643,11403541431752700539856694771985157083402765040771328511633664425781848770357456340153384557643610303011993001991220833037015342334980468,37148398487839732755914167914522191479724798569924206256507872212654609365488007081332282326848369473029503575175355007630749644992886,36659137365433644044502312638695254752003578525851299835063419823253947662887257433426960656021419688601232453119760575942317769339255,37897019305252352768003045265296179535531165261923178048059438485716899503086580798754838461390959119061189875000038512807557587906936,4565710882679911614943979666266663599760198334525023962893175502102997869414577073010168767824710545837873405306426053395369537916,1392033866180749577619225436033344370532564091891031312455281302029246518559798041632962962583025140095192117127253551081327429792125,39022723879969903747031370508021686689958072588208368398745569141545998969744945663394211562723033493942603076920774411884685584085374,39022727264576605172360036981791819405215045461981581394285060152965300593067031039681753357849898926310316007960518860475968306393471,45036969968687645557863945999308612582883945674445681033195278706152915640415072434880974209356698557538656296095091397865856,39022727264576685867668727197685246152689170556102654197591086066200076551171922934919941384137231102727606012267751232450092454752641,11403541431752700539856694771985157083402765040771328511633659902432399198353154221008337440511053757899422477881453714744940524153713026,1392033866180749577619225436033344370532564091891031312455281302002286571892647425787923590658833445195532338757326626216868067783043,36654863282286227710909059736226551098537429162358418540661998756988668442598326807057465700446439293308282578559774461144449897574788,36654863282286227710909059736226551098537429162358418540661998756988668442598326807057465700446439293308282578559774461144449897574789,11403541431752700539856694771985157083402765040771328511633661711904757270758121665830094844708893506519436411032316396409684642662297990,36654863282286227710909059736226551098537429162358418540661998756988668442598326807057465700446439293308282577350405829600059146219911,2568159390231886632518449594046069795659248418440634421713177695307466203433538177439799760722161859577959902317423737359856463796340007219592,45698025937477894156815861307341383622712350357409962252479927501427321431651383780706163419796413842386247508120114756170121,2510026011430153155510570687521191500588685267620054508434541167779297624806829928174128070641914358892711140883444805688350245102972383113611,38268557044760354134233417542509380664400185204466064346960393647047834995777476037557680296665302590384959562645040098169637002391948,38268557045421470626970815398553927202019976977854408496283500984815338479196820380034394360858245329990181384611889020189570567877005,2568159662857417131618240239011671750217000573982335638818749890638230410278538418335074979585657420511521933778778562347902029353244522819983,300276640008488777407767017359167906599218619698040164685103093817251171881765493399595142163508446883255551913612268072924666954262884755,1676260544810931056515026775153643837512777406735626646,109478932124239123687034596447478268451062132796759971270668695,39021679390385424152957071315373705054666470434300334979562100379340702310291806433399313257370258698978186822227202754539003574333848,553306377972290037077017828463005445830948596288607403510679621172761668377233958456223328386192788194730349441834926014050716,4626619092268315342792061500939360049635147928102816164805319651639792251606060518713973594998902422824339552502184649326967501222,36161329432558534853161012396747299733569214310706921048593602761832074491559069668977840251175476269232867823896172447907495236710906,1411868072987284859189491665028925850330984991127313330920615099254264492054309900369154268735432311769137350051006100410846747088799553248551811011424767]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 226736644897530520215930812967354292869300244575148226765008486800991251509830940231344592985119178534155999551542405793253157721985676558876290140924051123060258676503225138063998858995056278982378687374370965462306075267200209546742013958637660250523297645903920000562653039305124768969506072790099173089280171252278027841589476600007421648876373957927027862211179742833897144135665865168103615573537208017046416715121349669339221775556145159349269933799613506808062855928372864303975224651121454466330427890584531806515394726700951385401445741696237039712341943878018717555440679996028738781544074770555311385233443579673833758144863345352808380002520927517509548309776345893704060383049806435900237211233132470801989160529187572124396386631765150870798914744141200819815796196028871823259322811204869683671404175561227335301578760669206927002422214443234975571312274007318835624728430212557630769468113573619510576310860072759070263515737467147496528081937380487645026845067083413660904226428022133965811147303376722506332174594023404444346732318612568936140307187505583712197651265378145921520393679190765234377019230600359474962291024661054368634392735554817787512362484273561017708726965383391490959550141365394258299143519532995744367378126330815519273383942894894300012008358323495293714190711609053505054999801840921319989709608996083808754248406880561617204273414355389621959777655368917682147231193466657312574220696911675989168013207888113341629007890539451830218672413520038408725060291185273868250046051276945679258758167860168419466826656117214275468199173948868920806572381963923564195949423518550273823684581338459317775553087256076842194190266352010179721007566070909520430317999373796620067422212397100277541186224106429872880295027467876768327037764445501354360271318025259337305469976465280048212298207244621918565091821754534956064012910509801828510527741778139028721944142641818601390948567815837143066094926687724256683978796579377121206385989620191420763051771820646986220648364801008934624287247134869946357582101402121188900729438846688324373093525406270595892482796715406595974120875604494853152710520181886079244008830369874190303634452504311872299377634266267433419939077441411856637680827650239072967213096565064728552729382616096621097977794368150794840861329103723108726903797067709004242941199357348869507718451113628732768326718305915688269102078186113153226739182334582027145462790968389415272723109329423369637242233780021599019777243904864145581958562335929828788644488459990869596615352468275990890441087237334321345748075159780555560241844904024379149385730075853968303322808310816597606075783016386113836943715926420362843297526890153123788575718749799760906635438016252492559982083266512637084376806337230844387151418003872328548391709322828945283660941403194332811959337506721539323161926511577737708222758644974589965414675591359066429834845077261488107353248062713355850743837224048315297782524028420221902662636865452236776257286221601734155001464061637382533878376427134575429884870412638585791414264749956291724464936570580387098133057257932)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2532094851959754264715639576085494573876647504022969428579528084021112441362000539959248151094777296504976890375113388860]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 317 s17 12800 (Replay.Compact.unpack 317 12800 362050180333064006721917676680034116490002385228661955891592294006100451222327702825967697040091287021513665436507682570449831947887385802527671295847916387840380659343077480419493666239884136164711200655170401128319466353672974911711411061657176411755335922128865202044358282584504118115291681249864906438854559226281247213877605424946366544712422850773590979223701627514830239029700385632240250408061509299048955059829825391139867193725606941886244708802012643291092700327070912198947143408108669053328886118644699994687079457219230907180445765505386383136074708178853407672869556169975305667667872049285846203130597236489871490707660538143194071170714829365697531463590994188482987289784822768738172675876244693583294101987304116793083079708186689943680931062073969141026384763737020846877062876157056481936986080750938671306092178775088748066170692952903859951692483130160561540243287263510624645061444569756044396336893936302539114924341260913376067728971369458582467435805903220982924789223968564273067147051397567652142173123635488665087862254224020768066624487995646288724661863657692311160164129073004735234139703682488950663321660695434221138255407834656200320445750738536715844597411146439084577734372286536549258098746699179887902936395882673106707331003075932287338680401955253014588377957718558917316024672069799655881954877903933640651669999632464763691472813812270389671202422952171191563543758426638245797571555766114706229947533338879324863134877649570368240051403585489710333765241056196910143360112630124224653813144915610669965745086128730705432344141104042131499669750970411311588556560362250945577212575551529450367109726598539699283062247680050022922302498728516046759941016262938821029829477662686128846523505032169032240296313874749857943004406305395080866605756313930088845678614103992915800451217146953)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649200513485228020994076021185874138712098377995129121849475656 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13116
  rw [show get s18 13116 = 3618503058265649200513485228020994076021185874138712098377995129121849475656 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649200513485228020994076021185874138712098377995129121849475656)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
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
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649200513485228020994076021185874138712098377995129121849475656 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649200513485228020994076021185874138712098377995129121849475656 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=65 ∨ z.val=77 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=138 ∨ z.val=144 ∨ z.val=146 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b23,b26,b29,b32,b38,b49,b51,b61,b65,b67,b69,b72,b73,b76,b77,b78,b84,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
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
    exact eq.mpr (j14.mpr trivial)
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b23 b26 b29 b32 b38 b49 b51 b61 b65 b67 b69 b72 b73 b76 b77 b78 b84 b86 b90 b102 b112 b113 b125
