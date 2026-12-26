import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 46734412128261) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 4243765) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 70926889590849) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 123709890961621) (leaf 4506053)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 52615184480) (leaf 118209782161559))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 4587997) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522399) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))) (.fork (.fork (leaf 139104396091565) (leaf 140200551768223)) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 54516201) (.fork (leaf 4588023) (leaf 72018749857795))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 121510599237829) (leaf 51004375112))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 141304358904001) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403519221807) (.fork (leaf 4588029) (leaf 96211495673895))) (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 38118957065) (leaf 99509627953189))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 95119231787051) (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 130307766132963) (leaf 85222285795459))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4506095)) (.fork (leaf 467537224469) (leaf 70926621089857)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 4571533)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 89618989211651) (leaf 4506029))) (.fork (.fork (leaf 96211495673899) (leaf 455724622579)) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 123710025097375) (leaf 53598585))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 67626072629275) (leaf 136903762026649))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4243787) (leaf 102815008776219))) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 136905775456473) (leaf 105015642808487))) (.fork (.fork (leaf 58384681) (leaf 4489723)) (.fork (leaf 51809779796) (leaf 4588005))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (.fork (leaf 435992208065) (leaf 122606218076303)) (.fork (leaf 57285435) (leaf 4407727)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 4588009) (leaf 56367819))) (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 4587983))))) :=
  ⟨⟨⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418129) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))) (.fork (.fork (leaf 96214717030447) (leaf 70927023808577)) (.fork (leaf 15976165094388424707) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 4407775) (leaf 94018647187587))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 4424185)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))) (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 70926889525313) (leaf 44964896879)) (.fork (leaf 96210421899303) (leaf 4440533)))) (.fork (.fork (leaf 4587973) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (.fork (leaf 31339772813353) (leaf 53565813)) (.fork (leaf 4424177) (leaf 88521357598865))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 123709622493337) (leaf 107211712913411)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 56548065) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 123709085573265) (leaf 1252872095844639916863203786938))))) :=
  ⟨⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623)))) (.fork (.fork (leaf 53205321) (.fork (leaf 4358513) (leaf 851768033450251791294590943256))) (.fork (.fork (leaf 141304224751841) (leaf 62125695672361)) (.fork (leaf 461496689413) (leaf 106115691372719))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 2 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023349823) (.fork (leaf 4489679) (leaf 1242966761957119472988094644342))) (.fork (.fork (leaf 58203051) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 68725718556701) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464852542219) (.fork (leaf 99515801968661) (leaf 127008828317795))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 4243795)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (.fork (leaf 4522451) (leaf 70926889607261)) (.fork (leaf 50601672770) (leaf 134706081079523))))) :=
  ⟨⟨⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 57105189) (leaf 131403384741935)) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 45636067449) (leaf 443643552467))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 97318524477487))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 4588017) (leaf 57613155)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 136904298930329))) (.fork (.fork (leaf 4432411) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 4588027))) (.fork (.fork (leaf 70927023825015) (leaf 52212482138)) (.fork (leaf 118208171548823) (leaf 95117218521101)))) (.fork (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 4506031))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227417) (.fork (leaf 141303956250817) (leaf 123709622509721))) (.fork (.fork (leaf 128107132035209) (leaf 16516663028424859803)) (.fork (leaf 105015642808479) (leaf 124801482776611)))) (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 4473335) (leaf 58399683))) (.fork (.fork (leaf 85214097530891) (leaf 70926621089897)) (.fork (leaf 119307280507029) (leaf 458543538941))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(incC true 18 37 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 53959077))) (.fork (.fork (leaf 473577759523) (leaf 101716972740661)) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 58384761)) (.fork (leaf 140204713140347) (leaf 4243835))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 55530505150469) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 57729259741193)) (.fork (leaf 101716973494325) (leaf 138003407855771)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 4506055))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 458812007165) (leaf 665))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 61026049810471)) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 123709622493385) (leaf 80823433846787))) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 56531679)))) (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 4424161) (leaf 54532587))) (.fork (.fork (leaf 114912858284177) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 55401045) (leaf 615))) (.fork (.fork (leaf 4309361) (leaf 822053845287203943693542785036)) (.fork (leaf 132507192074449) (leaf 141304358772929)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 54303183))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 58186665) (leaf 4301323))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 68725718556749) (leaf 569))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99509627953173) (.fork (leaf 4587977) (leaf 132507192058031))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 114909770817677)))) (.fork (.fork (leaf 54876693) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 140204578857083))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889607285) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 52822711)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 105015105675311))) (.fork (.fork (leaf 4588031) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 58006419) (leaf 4440573)) (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 639) (.fork (leaf 140202833862815) (leaf 114912455172233))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 106114751766673) (leaf 136904298930377))))) :=
  ⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4325661) (leaf 136904835801289))) (.fork (.fork (leaf 16480616639220310139) (leaf 4440557)) (.fork (leaf 120407194820635) (leaf 45631544647683)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001))) (.fork (.fork (leaf 114908697059469) (leaf 4276521)) (.fork (leaf 58384685) (leaf 130304007577645))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4358525) (leaf 454248047345))) (.fork (.fork (leaf 629) (leaf 67627683438675)) (.fork (leaf 122608365592731) (leaf 141304224555201)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 58383297))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105904687) (.fork (leaf 66526426882133) (leaf 140204578889919))) (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 4571547))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 58384743)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4555235)) (.fork (leaf 4571537) (leaf 452368769771))))) :=
  ⟨⟨⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 599) (.fork (leaf 911196409186092209084383756336) (leaf 96218475782191))) (.fork (.fork (leaf 56138415) (leaf 136901614280857)) (.fork (leaf 671) (leaf 69823350956087)))) (.fork (.fork (leaf 4505997) (.fork (leaf 54122937) (leaf 140204444672231))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 139105067180253) (leaf 57731273269289))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455590388467) (.fork (leaf 123710025162911) (leaf 53582199))) (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (leaf 136903762026697)))) (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))) (.fork (.fork (leaf 87421577486363) (leaf 125909315919971)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))) :=
  ⟨⟨⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 58384669))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 41877512257) (leaf 435857973953)) (.fork (leaf 4391281) (leaf 122606218076311))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 35737416605713) (leaf 4260225)) (.fork (leaf 4506089) (leaf 56351433)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 476799378221) (leaf 70927023808625)) (.fork (leaf 136904835915977) (leaf 55827081))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) :=
  ⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 130307497681093) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923)))) (.fork (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 53746059))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 136903761928345) (leaf 4440451))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 70927023743087) (leaf 4588013))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 4358465)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 70927023825007) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 42414448713))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522461) (.fork (leaf 53401953) (leaf 66528306044981))) (.fork (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 128107668906121) (.fork (leaf 16512158879041675419) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 70926889590897) (leaf 136904835899593)))) (.fork (.fork (leaf 55990941) (.fork (leaf 35738221977645) (leaf 442032743119))) (.fork (.fork (leaf 4440565) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 466194883345))))) :=
  ⟨⟨⟨(monoC true 10 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489)))) (.fork (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 4571551))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 136904298930389) (leaf 89619526868995))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 61 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 4456929) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 51272843340) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 41743278143) (leaf 1178595087880760525202285363292)) (.fork (leaf 53188935) (leaf 4334095))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 87421577519247) (leaf 57252663))) (.fork (.fork (leaf 141304224751857) (leaf 950815326183454880137596502112)) (.fork (leaf 120406925860891) (leaf 119311039013061)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 29140078338053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 54893079) (leaf 132506252353681))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))) (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569)) (.fork (leaf 4571565) (leaf 4465183))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4555249) (leaf 123708011454623)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 123709622395033) (leaf 4407683))) (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))))) :=
  ⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 54712833) (leaf 4309289))) (.fork (.fork (leaf 137997233135739) (leaf 95118829920301)) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 4440541) (leaf 92919001391241))) (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 478275953455)) (.fork (leaf 7147429601283) (leaf 140204578824415)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 101717107974297)) (.fork (leaf 43891023967) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 70926084202577) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 139105067032699) (leaf 124807791796355))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 134702859460661) (leaf 40266702889)) (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 57072417) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 4538765) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033))))) :=
  ⟨⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 7 (by decide)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067))) (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 55630449) (leaf 140202833862863)))) (.fork (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 67626072694811))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 4243741) (leaf 1218209169838954549289179250796))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (leaf 4538849) (.fork (leaf 4440571) (leaf 4358445)))) (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 1178586625400023222798062420060)) (.fork (leaf 67627817787491) (leaf 141304224686305))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 4538831) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 457335431929)))) (.fork (.fork (leaf 4571575) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 30239724216359) (leaf 139104664461493)) (.fork (leaf 123708011454617) (leaf 577))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99509359386645) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4260209) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)) (.fork (leaf 106115557138605) (leaf 4366867)))) (.fork (.fork (leaf 46173003905) (.fork (leaf 113810124972175) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 66528037642313))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 4465183) (leaf 4506057)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 4374849) (leaf 125909316690019))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567))))) :=
  ⟨⟨⟨(monoC true 12 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 123709085573321))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 135804116066455))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 46734412128261) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 4243765) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 70926889590849) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 123709890961621) (leaf 4506053)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 52615184480) (leaf 118209782161559))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 4587997) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 4522399) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))) (.fork (.fork (leaf 139104396091565) (leaf 140200551768223)) (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 54516201) (.fork (leaf 4588023) (leaf 72018749857795))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 121510599237829) (leaf 51004375112))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 141304358904001) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403519221807) (.fork (leaf 4588029) (leaf 96211495673895))) (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 38118957065) (leaf 99509627953189))))) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 95119231787051) (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 130307766132963) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4506095)) (.fork (leaf 467537224469) (leaf 70926621089857)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 4571533)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 89618989211651) (leaf 4506029))) (.fork (.fork (leaf 96211495673899) (leaf 455724622579)) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 123710025097375) (leaf 53598585))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 67626072629275) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4243787) (leaf 102815008776219))) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 136905775456473) (leaf 105015642808487))) (.fork (.fork (leaf 58384681) (leaf 4489723)) (.fork (leaf 51809779796) (leaf 4588005))))) (.fork (.fork (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485))) (.fork (.fork (leaf 435992208065) (leaf 122606218076303)) (.fork (leaf 57285435) (leaf 4407727)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 4588009) (leaf 56367819))) (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 4587983)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))) (.fork (.fork (leaf 96214717030447) (leaf 70927023808577)) (.fork (leaf 15976165094388424707) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 4407775) (leaf 94018647187587))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 4424185)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))) (.fork (.fork (leaf 49796268086) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 70926889525313) (leaf 44964896879)) (.fork (leaf 96210421899303) (leaf 4440533)))) (.fork (.fork (leaf 4587973) (.fork (leaf 66527500754985) (leaf 55614063))) (.fork (.fork (leaf 31339772813353) (leaf 53565813)) (.fork (leaf 4424177) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 123709622493337) (leaf 107211712913411)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 56548065) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 123709085573265) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623)))) (.fork (.fork (leaf 53205321) (.fork (leaf 4358513) (leaf 851768033450251791294590943256))) (.fork (.fork (leaf 141304224751841) (leaf 62125695672361)) (.fork (leaf 461496689413) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 70927023349823) (.fork (leaf 4489679) (leaf 1242966761957119472988094644342))) (.fork (.fork (leaf 58203051) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 68725718556701) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 464852542219) (.fork (leaf 99515801968661) (leaf 127008828317795))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 4243795)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (.fork (leaf 4522451) (leaf 70926889607261)) (.fork (leaf 50601672770) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 57105189) (leaf 131403384741935)) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 45636067449) (leaf 443643552467)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 97318524477487))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 4588017) (leaf 57613155)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 136904298930329))) (.fork (.fork (leaf 4432411) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697))))) (.fork (.fork (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 4588027))) (.fork (.fork (leaf 70927023825015) (leaf 52212482138)) (.fork (leaf 118208171548823) (leaf 95117218521101)))) (.fork (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 4506031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227417) (.fork (leaf 141303956250817) (leaf 123709622509721))) (.fork (.fork (leaf 128107132035209) (leaf 16516663028424859803)) (.fork (leaf 105015642808479) (leaf 124801482776611)))) (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 4473335) (leaf 58399683))) (.fork (.fork (leaf 85214097530891) (leaf 70926621089897)) (.fork (leaf 119307280507029) (leaf 458543538941))))) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 53959077))) (.fork (.fork (leaf 473577759523) (leaf 101716972740661)) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (leaf 133605897822307) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 58384761)) (.fork (leaf 140204713140347) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 55530505150469) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 57729259741193)) (.fork (leaf 101716973494325) (leaf 138003407855771)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 4506055))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 458812007165) (leaf 665))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 61026049810471)) (.fork (leaf 52883652708) (leaf 455456154355)))) (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 123709622493385) (leaf 80823433846787))) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 56531679)))) (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 4424161) (leaf 54532587))) (.fork (.fork (leaf 114912858284177) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 55401045) (leaf 615))) (.fork (.fork (leaf 4309361) (leaf 822053845287203943693542785036)) (.fork (leaf 132507192074449) (leaf 141304358772929)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 54303183)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 58186665) (leaf 4301323))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 68725718556749) (leaf 569))))) (.fork (.fork (.fork (leaf 99509627953173) (.fork (leaf 4587977) (leaf 132507192058031))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 114909770817677)))) (.fork (.fork (leaf 54876693) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889607285) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 134702322458677) (leaf 52822711)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 105015105675311))) (.fork (.fork (leaf 4588031) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 58006419) (leaf 4440573)) (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 639) (.fork (leaf 140202833862815) (leaf 114912455172233))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 106114751766673) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4325661) (leaf 136904835801289))) (.fork (.fork (leaf 16480616639220310139) (leaf 4440557)) (.fork (leaf 120407194820635) (leaf 45631544647683)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001))) (.fork (.fork (leaf 114908697059469) (leaf 4276521)) (.fork (leaf 58384685) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4358525) (leaf 454248047345))) (.fork (.fork (leaf 629) (leaf 67627683438675)) (.fork (leaf 122608365592731) (leaf 141304224555201)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 58383297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105904687) (.fork (leaf 66526426882133) (leaf 140204578889919))) (.fork (leaf 15971660945005240323) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 134705544077493) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 4571547))))) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 58384743)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4555235)) (.fork (leaf 4571537) (leaf 452368769771)))))) (.fork (.fork (.fork (.fork (leaf 599) (.fork (leaf 911196409186092209084383756336) (leaf 96218475782191))) (.fork (.fork (leaf 56138415) (leaf 136901614280857)) (.fork (leaf 671) (leaf 69823350956087)))) (.fork (.fork (leaf 4505997) (.fork (leaf 54122937) (leaf 140204444672231))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 139105067180253) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 455590388467) (.fork (leaf 123710025162911) (leaf 53582199))) (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (leaf 136903762026697)))) (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))) (.fork (.fork (leaf 87421577486363) (leaf 125909315919971)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 58384669))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 41877512257) (leaf 435857973953)) (.fork (leaf 4391281) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 35737416605713) (leaf 4260225)) (.fork (leaf 4506089) (leaf 56351433)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 476799378221) (leaf 70927023808625)) (.fork (leaf 136904835915977) (leaf 55827081)))))) (.fork (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 130307497681093) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923)))) (.fork (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 53746059))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 136903761928345) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 70927023743087) (leaf 4588013))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 4358465)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 70927023825007) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 42414448713)))))) (.fork (.fork (.fork (.fork (leaf 4522461) (.fork (leaf 53401953) (leaf 66528306044981))) (.fork (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 128107668906121) (.fork (leaf 16512158879041675419) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 70926889590897) (leaf 136904835899593)))) (.fork (.fork (leaf 55990941) (.fork (leaf 35738221977645) (leaf 442032743119))) (.fork (.fork (leaf 4440565) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 466194883345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489)))) (.fork (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 4571551))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 136904298930389) (leaf 89619526868995))))) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 4456929) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 51272843340) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 41743278143) (leaf 1178595087880760525202285363292)) (.fork (leaf 53188935) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 87421577519247) (leaf 57252663))) (.fork (.fork (leaf 141304224751857) (leaf 950815326183454880137596502112)) (.fork (leaf 120406925860891) (leaf 119311039013061)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 29140078338053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 54893079) (leaf 132506252353681))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))) (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))))) (.fork (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569)) (.fork (leaf 4571565) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4555249) (leaf 123708011454623)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 123709622395033) (leaf 4407683))) (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 54712833) (leaf 4309289))) (.fork (.fork (leaf 137997233135739) (leaf 95118829920301)) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 4440541) (leaf 92919001391241))) (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 478275953455)) (.fork (leaf 7147429601283) (leaf 140204578824415)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 101717107974297)) (.fork (leaf 43891023967) (leaf 441898509007))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 70926084202577) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 139105067032699) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 134702859460661) (leaf 40266702889)) (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 57072417) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 4538765) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033))))) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067))) (.fork (.fork (leaf 4522453) (leaf 53286355050)) (.fork (leaf 55630449) (leaf 140202833862863)))) (.fork (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 67626072694811))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 4243741) (leaf 1218209169838954549289179250796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (leaf 4538849) (.fork (leaf 4440571) (leaf 4358445)))) (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 1178586625400023222798062420060)) (.fork (leaf 67627817787491) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 4538831) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 457335431929)))) (.fork (.fork (leaf 4571575) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 30239724216359) (leaf 139104664461493)) (.fork (leaf 123708011454617) (leaf 577)))))) (.fork (.fork (.fork (.fork (leaf 99509359386645) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4260209) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936)) (.fork (leaf 106115557138605) (leaf 4366867)))) (.fork (.fork (leaf 46173003905) (.fork (leaf 113810124972175) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 66528037642313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 4465183) (leaf 4506057)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 47380054034)) (.fork (leaf 4374849) (leaf 125909316690019))))) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 123709085573321))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,8151543455005983469011308596,293691324573025657984432313730917140805674176588,64095750325580225478420028559445,3961659608259595000986059673687,64907355517322089671424346120786008,64313627772494452406802274422873,127596536630518583394,116292382422731106390115,8451416384296620163979120742,8448998237509485726276882537,8451416384296690532723298411,559878120757257931113495510918467723,293691575020847711795141422774628210587077808273,147384471708,122368679916897112228,8151540208379026496130224293,3822993396831870252159535780006,4476666848432160529054060122280,4476666847251496850742610890921,4476647504438383016675815592106,36775956651,38923702444,44830003373,45366939822,49125494959,51273240752,51810177201,52884050098,53420986547,53957922996,55568732342,56105668791,56642605240,57179541689,58253414586,59327287483,59864223932,62548906173,64159715518,64696651967,66307461312,66844397761,68992143554,65205646986681122304280148152515,1895449268420,1901354979525,1907260625094,127989809984170758344,15624128417435859,15575371702440148,1038482444534174224814295,8451416384314775299976958195,303476245283290184458277112,64095780548725715844149396214009,1761687081220,534384122154074030099481116688617736,104190723624094285271306,120540664076,122688147726,146312696079,150605435152,148996395281,133428187413,149531693334,64095819234351943512282986811671,129132171545,35846829956313368569079710816250381755060507,146526066145070976717720180980714884182208438309155,121467608145554379049,117432083801528930614,121503834853592469816,1344012992422486294958008871585589908982561201649193284,244597424051107799771622916636940865862,252573684006177816238196290913606439239,2463393257442783282781575497708329298726479858864471,8153984033592630577723019610,4482700129461215894136961126892461298012,8560440773122258826367439201,106551312390378294972770,148461097315,146850484580,1840079802725,959924146214113622600290663,36445705652742535466751945144649026312966508,36565485045898705805891053006465008723399021,3644632100508856551023087980910,328339924373105307060460657119346495855,144701428083,15324652449206647,15271869448294776,1797660381563,1803565961596,15320253865824637,1031704150026294503215492,145237709192,1798198038922,311057201673539447808240220712296157585,150605697426,148997968275,126769088193474859413,1846523040151,1852427899289,121503641340619854234,1834710438299,15478992077164961,1028742545615871454319012,1025495918658898573234597,1022249291701925692150182,15223485031092647,14682447462109610,8451718616184010128357429676,337644682622688423273093138116352283053,121467801659600867758,15474204284391855,15421421283807664,148459786678,123125328636371276215,15131114779873720,69235813989854400959545846600122,119089606531404501435,126764729727234609596,38682501290526603175637321275183071092642242,4721985020816235739213540194724495856070,32129357318943664109058115315831239,3268289863133344097525284803016,70581075013579181215741166588363,70581075010332554258768285503948,1051739546661867618931152,567179788214572678761046820105851352,147386044889,4615343940339763719919879950810,225985959985051634747715398348646781404,1051739511868956834992606,316886800124171880107262979410813954474671968737,15025548778312162,15175076990783971,15570967213478373,576414167304315092601760240004043245,127197027064102097390,8536047980341835442569941488,129132630514,165284424211048365219240940744861900420864130508481835930111]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 20901516673702252915443334246660226517567858959401800568519289010675458837891280787134518132289678967237783799108563508866785325042118307184694938373324228842537914192038205261973981967045212127788140418591195837814113429586140361063546870834944023348051862115309973477310435044848197183777627976421304604619429929104635873613600186724270497590265669141363926834016794014922782937073902673944904518734114833387144547537242205398693367680432569271179236643550499656511722012433201712512734077344498381567434901345076985409328252211598064644769018021065605005665645210721828815863190666562206057503658483560691465836816205755166065673447668676338113872580698746526845733781774392340363388192149697451141839950676158075397381074082448269682980000606412152463729053333658839286807092727950289363319357425069367937296584016580201042817512214945778453524689805466322235830380683421587691391572993778983013397417496980947170898721086198955943375102414597870498357612348469926386658494189957535022008126951398098589201305447650603836369036717668232652028736012210761808800604429081296610480080937882510190680337595439990004145692671028910613515339182900762771214376921889867488130843037186089330633661123972341144361536959374005847560863162475195560030370686846691238840004670445186933511268356787627281433795538988601793123248646383420719522482554555580063839824238483225663014073513259293212272723029346026786030028954466121078396833115281431558135072409388212142303263510688527924516333839522596265732705214540753023796313007343743504203326318779957107682974857273722472205902973099879209847881386267513140507660319206505214106991888139855370295262861020766023991853583881049119413046969499310040077450181979684245363040857134863480406742640917942973480304068145039010473935269002304521725136023617935337673688568937517593447367683759262292321358982214918860777124690162861240754659546450329575069192843957052383834518961979997578763892910703862005525641690685052974378852000677303681704189974525732431189832449310473327904410153153646845560753078088626671982750270054704976872753842062010771259994360048776808451349258098654361867965755134050463860848026041520738685258269145468997565900103386803494991275864421601869327340926583724253961155334917360816642329536595812280823349059516351824227980622176102459446473480050374353498054391355989753155811148044654021130176872447343195528441625238520880926069200751299977145193452563826382470371148911995603520175895575060260613738419025256928925872786989507757875362240776831575888149387063618144312666769001530250337252827474300144182048808687724692813538211840541300811206659146283874963450761984890336576290727286213544057372614207559057770005698294924293145006765595684797699738749957513599076362223580043839062497363415841512813639842805027505725791071280572287100489218901516855104732615934908051068702143002461843309434548216285566991799237078054808067595543784265041825303646786330195174464765600508329620096531982001414401384075911452045246772779713305811319725885012322554573259856728158510772887747772337979947866140524703636647256187437128180007330733555083067050050199709720603078459160368120097235499087036274624125897977745603443557458712580315246834228808560586184935930248604788109008232401004878214580799817317193029973914939139243293009099241541184525132067717446976372678982163702439799745969024424348970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2462637529789495477024555135287505791051765194527233,14928779943711236,122296565148254540293,127161046494980149777,1051739115552189626389010,8615850366254026133736362515,8398524109233535368553402900,8345329897430965788102201877,126372767029025149462,8371927150906203168004215319,300618112434068281346692767239798214518072513049,27585295333006009325259093646643738,38682441475266792854423040603865357403099684,128386126751916298807,8451413137669663191098036812,38944454999495923014058473184825947,1041729071504341245629022,121503834854666343008,126764681347112178276,123918058929422537318,4971874301383395579727426818663,124314230557874655848,8451413137669733559842214505,121936281575574475370,150607008363,127161042247548441196,3367337155829698736964179202669,68800059097207241285037682954863,69235813985132034476676201386621,8533844405090736984523903617,1870148244098,285804709538530755002259443106017907331,20317813697816991218842523804273132347992861403183682181,15122317612913286,69907439983678096490954147074698,38802250111438870547545233278157514721038988,271180767299596173564473761249782141582,70581075010332608579074835452562,15623750214062744,271179793743935201531046476141237637792,145237971618,14981562944295587,35536663516926800410117125085893284,69235813991036703948119510979241,4736615763168766612058005986942802563755,120540926637,4391827956366854029754321844797257650863,133427139248,88065510182463744664310256677642258312948668699317,36347989611633514874268630997832375,135576195770,69235815202176403069772645077693,69235818830280045900932190638784,4498792517521652513444419076240152007371,147387617996,36348306535165232635871158169146064,200237143608161020100471015685572772423222267712215,14590089022247640,2439313500914829728055489241521398810153691,43893531317140859200334999466349277,303951522894904418071658443097244997797359456997,303082401606292808860307489078749958887,297767761025218769955777777254577214186,15623756119839467,121900248380509000428,4446932103659464068746516370158,124300333807,334986226591506927531424716490396046066,29856826167368552865974546345759475,148457951988,115708826357,14827588903342838,127596536656289436411,65232436795388000855261361050365,61013925174398075697569668400157438,2463368236006670531422410694632427387264870148838154,1038482426519775446143757,36347989618887512621907166960292623,2373486465151987193100290011247750661833785979540243,69927249525980883532012458185493,24015571421208787734643801228251929,1798197318426,122296560900822831899,1051739561584473791107875,576495316749756603471949587488772917,14179337922351927,8451390411280832438460289866,1845984662351,1038482372476579113145168,196739374185455023465907422772568724305,1845986104146,1857798706014,271180767448148981820602349381258843035,571203541823630356500945458866275180970346082971300160795997343890224090541744232211787045725067165143972,140938351525,24097404239790625106329511669011368,117432079554097222569,271180036934751020713509114522490377131,244597423456874819511891398246761239468,1031694024579704590013359,133425566640,91502350277369949736028599483954498310119291525400208321976783790511038,2463394331079943277381742969529662889707948526900159,36843219267795362675362925625846765180785614,87698662417539290579647238662725874018695396103125,244597423595527730689330853911855600598,294727840996220448749187999027135463502643303385,212692057483966287548131021742082003932,3803107770711970567280909095901,8451637450077511537241461729,14836409692427234,200236474558579816371931846038268112725506325451752,69927251863552292394157164565482,311059554541992192645243296406311113711,4437086614293784211702045217776,294727710327791551108818029091286209703650104308,64551381168808963453445864526841,4991683760158820886944415486970,2579121283278842985553330571960260130937420344562687]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 13784859284413331244004722063052545411865503679528644544211391708866133518482959598559421160744186277748069842347779756590533325074651483281047132865688201893016161178397746229959684629484366331229062477926244412633265295018755089097251958937187562351846486054346604946833110248480706096638557838485997611559704226860783300121237316653199784229886351236914763141879835423571538539721059642588441294699152837568109474012241819534230783593493885674013257633681903555761259404155484976454453703821478374483213754726858389186230723498137761109161032932004823663255304524585467772044221455757165416743766886004437964115814749065446982001752846843643123571937154588993323518181375010303681681489376519959473682260671757847402513464016403235711365876347559601766974501155918539783921947784990013503738151571357979072937584368304338704132073104198180212090563396803626457572761217044095952787239045020843882116684666187292759551255753196035515872136117650616979496003662230489461542600938440498659808937742705006334841161926919418433896129841453136396345142184105984990059814545142032901794088986570916042132056488066366036448225551527159240986784055745515557633025802484456259649778973028083557074386150217979469107396430626329922944773024026220320246734531582621448945267929334056470854130222067635619993630198125809568513670972657947731712814245413536120240819007328663850349239305760697873274712023351626216542286379366872736312387188066993810866606677934668469352865825111635336558550294895163935698270284475810142648426307164677807839321556806554362194237373303618305625190115490209903583422259891323485475950728865141324490867118971616010844037530460543128038599288436446579738773126159477674777893875523092888227732207262597232503794011054117219463472132248494384762985509462718206579646674285806156207836288550898039815055265596763400130102649014168460817918331520287650857236942483812837838256083957862271256723260550483930446974607644071876657520904348973549134796046675015687191885210817202148407630127965929265522786398268836979743676168096991171215832622272320585092273321804172789771747953928556904961197565941078831417624996813009845177259073325037722276051703957988295320603409809702069669341491689305016214365334584343958250302300586436837335153477499675300444525616940293721523591729744331475364058999521237030052630721769435403107499735577321223060270537499501119521612206201696808650624256386569025692773758197809081513114437442182798641203648844813087575829085124862951091824384799470473383041937508625421825828019050548614192977150535399026641357717934680065438168929363927447766968191724744034263097802518304975046931879859284112234336938504392917056717895688889670664012467330134915814617759657238285164772227323806187190551812352278483829646310073974095079845670617165395015696223713640560667212897797810179410843236037143960585769238498222344863718685927752295369382310088289402680712786454048852659974675267632767000442213855534472706932640892421736442078901888309032893291243905179550649116963501480604980281365371618546141157863210404658252904982891035800808516874205611828723221058534508370934424104129421477957385896128882817588286107191347922418855709607087939718403742922804075647066664567973092513810044889480703793598446443510884053582747128520986357243150420545332)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6384875891074978738000994507297775034817111630342965444481919513210881411486728,2463369707855853634443538035989833382056729543545865,20317595177274825520098083668578875383694102652409451538,128386078372599272470,20317595177631637443274573638843446876056476436505138206,67037232481264139153659410846776,66819355034349912225277164983353,2479444441692540809693071748245313149370074449155132,2487482700697860775743192014825252705978182078141501,2495520959703180741793312281405192262586289707127870,2503559218708500707843432547985131819194397336114239,2519635736719140639943673081145010932410612594086977,2463370778291623163913448829704310469178081830605892,15276268031677509,300614889265531668149952998727319478768526005328,8318655609919902329097786457,8292059241888380487254250586,8265462873856858645410714715,8238866505825336803567178844,14735224557114463,14227716433974368,4575714142308998702820921644129,5358039045545741793034449818723,147385455716,559878120757249813249022404493907054,20317618562014646660897754868065341828947164715521512573,2177967339659789561440058879420840522781825,4338039321449963725856814863490,4337971620718603565688125330563,274454940333379726998606986,37971137029051781328765050830296203,4833217761362263787724288038028,421294367103650763676086441013646765377083013492206781189237249176,148459984037,123918058931033347407,4912455596463784758257938601431,2652263443613414428644572262793740721890488691134613767289820533386347239069595990748555887333444876178712872607019241947710891044841587840475,36348613544293647100473241506715101,303467979844908465599124962,69235813991036703948121926899171,8451637449356935600889206244,38682441475266792854423040459743572257478117,4437010450196026847613479065062,2931588308253025844315112642024,29857420400348812579478538015905257,2069083619378608670623304015164262036444650,40891873363221060489675868710016491,37970849813664483375029323816408556,36348603640773775629367404450026989,36997363477330665144080504037938670,24015403004543931401038843736167919,188763032536238681218568994381411784176,25962752096817538778953089885312497,36348613544294089912409603643020786,38620193939783666787487944146785780,25962742118342495460176383590798837,338973910638288843731364207213693212150,3961659608259324778411347678711,4912437462133768681051288770040,321692972949234104031969997296585807353,236621000826574076888484617188686304762,3644650234838908665829292250619,3644650234838872628229737813500,3644650234838908665822849799677,332327446071478709594743429250420479486,4991683760158784831759117456895]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 54235662926269809671075149121889078954356053818680380084126653854047815205047591693411526871056503072413131078077045029866069447306464521511163423515648659831735010713373364887802088039616379278374398912204832806933218631175698852364069794881437311153816669031750499459077295096050947574847381798166265399959636352336849873541857025850828247013399902718757304459855404620774322896751327847408620212165385307603003682589698517135187023292261858960511161545559263281805244804233498965833002171201779283567595312777016669586452324891352228403142194419927729074278525283835413213873925646270761704204098313148865250036648560631677322594214081700176043517776126783654590435572818820652872576320356706377199050706347291792044474694597889961121599803698988592592000445105775781166519628819075850960988772239041640844420599516610283481171926912526324043824791937418739609652385275847702339043797359605604784737985335380347143457500057400678546917775958173082908420241213489134217602249848964935992748218769433197267118255796486814256746393680961856467498620217351935888729380837468577935008592662900899985544229759690116565545812826015768902622602985695205695167710686044643445564277636872125100453455435354017738437994194482442961385154560027592464462505095192146941828987487518325999816492180604810575825570428257176002568538460686421225720758679303219135412222551007903380249570725923015949901392433897135963214601991873368024832133371597909955479772600097579651102008225273595412101699767289222722836544327620873072431287196199908567765396167845432080480182820978978024264328258411190718676714338116380289984303756822354122399706815186237444520122018326253019033289825004454819426464614232694880899357685246966543751907171065408988726215884406269367552154672738017037039138244993830725317012059400262005880126894265770833834108727223473566387192486965821829438312763500963896265492114194600881319222145972307918661698174440537837941569464259373678929928086266281709113992093811948341073887652821207730297785691962276089630090261259652274158821901760275210263845435103765644754219128568852215745819389963454112252570128006724628315310282749306333525278687982137227959219674871085359290999600341891237386140337549030204731932568004309938003344038556966471792175883855357753826136284276693673841359218416793158346443678822507942877644332345657164822952730098594200758777787742093436745137151632638224181135150817404722859029812300359367429894173390731515789065146529779764388505962916011785967357092067054599593601606178458633497299575582581838890547635376981001398179825602725467619606382694628729851380266288516925752914838639514023553316580763576628982099845476261534288117459643173477587121675401567478719824875217517900509142622196326519232953331683625234413102070430522662069804824735699309990959926697541282187044642307485479153959991827114404574290643899062314552668316408077397595696903914031198851853308036173359631244427828949683160652976241935935258334770968976352612513627824912097928395627768991477264106252232582521182098181027081094297)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4991683760158820886948710454784,3723878398533908756920509666818,4516285765982939033117443495428,4516266421989107470946063881733,4516285765982939033116906624518,4516285765982812925730270483975,4635142516864261006841076127240,4991675297235325671585865274889,4338039321449963725856814339594,4833208089955706870690890389004,3961620920271913868842934474254,3961659608259595000986596546063,3961659608259595000986596677136,4575694797429831507103957063185,4575714140242945341170752362002,4912455596463820795857493038611,4912455596463820787054957565460,4912455596463820795857494087189,4912455596463820795851050587670,3367337155829644687171580990999,17886482683724484462611117558742764188945847832,24443010694355593273983278281930270071192000025,24442929023264137740714336674593275479185659418,1762224018971,1810011362844,1810548299293,1834173503006,1881960846879,1894310385184,5486784809631421341623958738465,44785719597174923942692205560665634,44461201043516497215909049540089379,44947978874004137306083783570953764,44785759216092179555256897719178789,44461379309302662587322272380753446,43812421430149504133847051557017127,44786076203709068153779755927017000,45435113311025921607346067968169513,44461557650050641426996599906440746,372204610532911740553959383720701826603,4736716620114328340358944851130610751020,352258076017783333585737262795894167085,350928848021998417712833455735613822510,578212002633638396551788109022762543,4736722380576216223084564762222084167216,38803245693227757678421519636638503999542833,146312173106,146312959539,5397653126802873961831221794357,44217812128272677170821682524657207,44217990394058842542234905365321273,44218069622222537542325996582737467,44218049870799285927118155486926397,44218168734806821381909232891008575,7883151592712914041070687813,139865724486,139865790023,139865986632,139866052169,346276550036751212157670131024632616523,2836760639152245844196677129530331121489485,42269690494910352269497032258491983,42269789607494636109080268566763089,145239283283,43893333193531506056603218662594133,43893650181148394655126076870432343,150606419544,150606681689,5556109451831402637018309695067,45515886342906384077954306606962269,45515925961823639690518998765475423,45516064608692549449367529447626337,142549751394,142551324259,43080907650892724086363831092516455,144160364136,147387553385,5437267208060006130627993769579,44542568424457712653901311507502701,148458935918,148459656815,148459722352,148460836465,148461033074,5476881289317138299424765744756,44867027501375695995801217406473846,44867086978116139380684467528078968,148998231673,45029346254945352744076045538367099,142012094076,142014453373,42918648374063510722972253082228351,4482841781572202090898263411151802996352,125539552712201344642,126332283006326478467,69235813992955435547764557420166,167520751250841859382268319377822649114491340833369404577416,167520763223463272397027683758400368558027645468889357325962,123125328637445150348,11245419126557700415155832441857831637219196677773053573502836250256,127989809983096886929,8615846824533484254498002578,118693294010553800339,119053577582696928917,123125280256248845975,1363491687994654563506839062950099291920629539451988656502445722,36843219267795729181776880734129774940722846,36843219267795768795858137866298572786439842,168599646070543564660691642255803045945063390128666589632164,554523564621892117937061686239762086,554523564621893003380777224298436264,124710789224084608685,125539504332078913199,4586521565243464228630873813984763254450,125539552713275217588,4601143073207005451210001295472451393207,4586521565253371375722615702271308928698,127125013299914675903,127989761602974455488,121467801658526996164,119053577583770801862,119089610778836276936,120710959421247788745,35977481770104450542845645762856848493483722,7991968198422224904444122828,4453598765664926688139461968050586982094,165313915777686106574238527095725477236198036266282272265936,298786750894781312776087301023970678516867602132,3049092192575986951805936803254530428999382,2967424424514961720574726897470906058249945,2989202495997901782236382872346539223783132,3010980567480841843898038847222172389316319,3021869603222311874728866834659988972082914,4476666850645769824497083455204,4476666850645913948481252333286,4476665639506340921022762555112,368212706992155906232803714149001893610,372865004977403111787967038859983099629,367548092994263448296351810618861721328,27422946894268903300566948704786162,38620203875944978200125131056846580,40080557174451331428278888808519413,36348613544294975410179332346222327,36348613544294975356125141701498617,36348613544294975410179333151954683,25962128096456232452716146101065469,25962752021863695240988312292726527,25962752021863695186934120842270465,25962752021862809743218582783792899,26773998937976510772478590708946692,38782482959815115313539482408294150,36835133924361464179372770690438920,40729594281769365617581106337093386,40729594281769217737377141439010571,40729564567581497429406656335910669,36348603679460730076663035773032207,3049097510704993905522597597623754572601105,3005544026357473576047363135114132470994707,3049100169323353699370675084865398802061077,2967429742643968674291387691840130201851672,2967429742644047912125308513112351477241627,2967432401262328468139465179081774431311646,346278578495595070196581451335937365793,2836744687442572381413774947629590805649188,3021877579969678622293605116270857345144615,29856826167367814509814035403675433,212681753306747125441132805437084669740,271180767448147772599634829572731311917,10750184348445281331092560629594995633027028782,51427535046832368612803519966610141151365862663715139806041903,2447661063330048512720323292452462393123468067575605,161562561265186265542407555804669180825998731519280063551291,4331965722258202627208587964369940354880,69909253375505328485190044751684,8533844406189608695457748806,576495772311708179106422151288788807,69691375927705657841269740214088,37212347222892514637212996701470864545584970,1051738321682768973371218,8478009210553279853588748119,567164715056655078543100153860986714,64551342483182735785312273930075,4601143073207005451210001302069521160028,4601143073197098295116248308012542859101,8615847119681389467405227872,68344497162750221343874805241699,220668398816215579109637179361285019493,23684758059905810418489893410295223799673427814,7965372125988961606546855783,29856974733472189069246165476153193,20449317397557808984662925315711071524414400108834166634,20712691683681288678605502661463685650860123756666394477,565232676908339335781865885956937609,36711272118320581805234073710489597460453262,118693197253530556303,1051739150345117590460305,8315993670693051880072976277,8534839054684247048303482777,11317822934017877740000926671408590366481162901375874621549341415322,68297809619693227273477345739917149872511682560794400573724580,70580908382810644895949970020263,1390408047244810152659487151191967752863607793109952377965877166,4722649634814009722271933780220228704176,559878120758468183801602772959041462,1393962083591657975272665940582864705296312,298786750894781799593531869921193022049281185721,559878120776602071095822210579634106,3644632099475280368362979760059,297767842768886324823196557418796849084,8425041082045989695397926845,44217574414771062262949809348253631,8424816769656296485252339648,8478009210553350222332925891,2528404746543126057452895190141308630528548189345732,771894371747635569340088828707467813796455296419388605271695101884847200199,8369199393371902083465058248,1390408488774143450188562333094909343320733971176435472490665929,4601143073197098299838614790882188072906,529029348126754341461529853155186635,4333299087964585534618404165182371764173,120674877847670691790,124710547331526498256,124710498953014876113,36997413008231601166673140751898581,1041729107541934894618582,1048517509358860717889495,69909257002875335211928843458521,11391564075256762717425488181113276705511776248049602244953797400549,294817087559744044178730406011473576973830297577,576495772315336434556851234006439914,8507248038050211569595914221,25962752021862809743211984640284654,11010154433193766429358441881198990657906973064599984314358,38803245693227757678421519348375142498998263,8507248038050141200851736569,38803245693227757678420338630653635521320955,19784839833922971281782824836374840477356885351466113020,1051739150345126180395006,70581020588572403775071220209663]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 618567654533241732619104847058185405448172743058080075431587606999731150037778715446123064154526418173056323361771726454759449326974893569527423667878162180885193363465584747618671460044556899509070324926726788686429267917832946339724672490845832354478123510361906321357826395107966451228000702550075469126190823518125030349851483229322074369305033497650436438043375426090274205699460286514821989075995002813759942345492272711318659690284744199111286325906968857184113602809988535352758043125568233119188605874810270944300906751551466750797003508930096416960759958848801837818488633576409146127614652324859868188965370454518813747011994862239932960929258368629839280526903198568729646959809874341602311184558539266965507454090140107113515453238552977317951464888304452043795128862561105965296862140941213408403505680145538619940058779897875983902556330587233589649653009961979683501588016404549942095701962478206008376367726835145602558895926692684643303727555006720529756448884626353656787884543262080849450097251241790188193718374954809442886201928433354252726679662403800054829017736575144401151965726156260175196776992926743203569700191119100661103304999602903301426930033478078691919248674007176069685889223921451406506166461125644517851000834880110714220858604449045650183806320344777634335062760154664250542280133661675858756701033858297940011620473657110887066357606590114167462502884550586463877153716446382302020824340777520834318259104832516000786122718189819326854368322362939739074023557802153357750374742460860701563196950225668473379076646616309991845119011766844765374355474973226065410216653589485259252981450233972866041936707831419653778064938506988682127614514079112865266663535374953449839115737438395414304437931508032317254145903342341714161043985676995989720381816417346385486675220204018073221885146984086256252055882814713155854004628977023686802894563038188617919890917371198266828456790690966494821252893264794832789113152003804189872558790403532582616799319708072362403575374413898651425910787065241583695068438461807158541389341620957894386128285691038078370952449425416253209891759300446682286124859031308303334255523659338552615983882512343733872056314580640818758997275730791198007415510195759895047956039540379320037167879353465561166809046288066988877189191080835663998888047653590201832273978018509309173621067404610951342147359860077013909830423710195846550816857915687392339773734181845602280895160376590919869182873320996877387445621787671303838414302296024383257445906184941980033180211962788529249231631541710915088071197174447655840018896058922738346390267134561694033185132662347539866095844216069085165838036270399191240920609469442349090035846317510970100115409728586892235512869849961928140771229824695347779046969398970217531459629233575207687580487662839955480914454621889440788286517261291923099650628983614328012824639568052755026328260005161626603966919135467274906326454095971224538303117563141522359061220896512510981138711365444993218533258317380875158406630206345295354913668062137034513568099931895591445508832432362207959118887392048004187103258084746644262591674491301643771290440252856759668570682702569053695995729898798371729823096548948065583232217880584163815920350365613421860446166715261562707905824651018407568962432539062876847536002043451755965451568928605982977096117096068216962141310660827338012266782690138788129446841831939139237136025311944554468104251861717224162027161760128909058115029389838752250361625620498075159097497461760365780441542439660040048628598957839885452180211240875565671921584562537331389794455318251751001040825108905830090170557067344653137637048836801599273053636767755730287201974824510726921923725955909135822136466793973684138945876739914418237248504038)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [52814989878483836185801756122929566613480960766560275300179606117955877568874911757,124710692467061364753,124710595710038120466,567245862637950685594807562069448736,69909257002873137187027163322403,8533844848983537250784548900,161562561265188049732697185686776405361685330871850929068069,8316000163946633762586662950,36997363477330665144080502691764265,11098592596102721767379180315834132978034172165337971739069371226158,8369173125208409307160057907,21268923138627950267276329494016416511377334763762227256,38067225435891838160488710591369944214870079,51297048954964733544243685915141907425821370901926183700003741768043585782243498053,1390408488756184518069040194048338476741568666719482192561543254,4677450348870318467740678905837886707800,2529427459355003072871142133728968144494813825046620,69909260629505039838295317289055,4646337149809901472025286522787135920224,1390571791481019187185786859507551613688175079560342077209417826,124841914591541608983941306365538188048857600222634747844424236943734604278767640356427885,4692071856823952525224060317288225380470,1508699382626204477849620033423121819631508835466483831,2529505155020585054826094090443733931412587174959231,96426287552760178590083887088643480094873751137565415362533505,36348613544294089912407404619765892,69691365044866163489617900804229,6262785655010401446158420822477384387749217715785325763351961292373838228723855,570911811031784087508575155484432528,169771786694045369750105389278434753534068467829212704053403,38803245692984348953718776250015560152553643,20721706229928632769135362868149275509494318279295408307,32535520538808461316423058459728052,3442984308876380223987423580378045380753281784708700693654829499646343403987853247294576837,169752235403277916766736160803166245725661584054889512704213,4722653366836945422578571457546304428247,35498386128605884699597656324034126441191640,2604038616136992459899259059235822914175283124672739,578212478032840907416926284342532352,314495450295464805155198433259108709618405316516200673164613142826727058015378007729765710544126016330503678773349039291832505243122375053,3499679157827115806713644964478459520745468971428591431112163874022797103536054115397671342,5556126378859164795056664385970,15543211440872602700695058782893948325558331364453489967055698728100236631287395555769,3442984308876380225864981699060598840873478769661782502450221868281760011476649677852809667,1416361592760371643186449017792082095369064718078811918422673533904067406848378456939631525208755387760032909781491530570789523448792508677340069833578971,28204924970242048958104888648716398223739505337665074170319260099005138173265091723839206955494,24978228587096913426003109154791869060856257000,6378725541377515403221973577161137876445803769590503363929120909862931650731928085872828926147561461791565883764606226991594139409264744899174879717776462007347708008940,96626879069213498647915851905217152209461401074133448116269003388717183502541242907586132958267010966977245370592255613144771591418818212606777587162484175903231]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 682545890704289740608108530795732733553292968374571393731801236131636229420118257095841800158658539543396247783911821149438825811883919206528420582865772548051880669336990056713280534571325305589245041630774138303328422414539728095816722024714523535012194901330193675055043495080518768918826998675862191186802640331087033918665021952076595538508679446965456041489861732563272525494700333166097401771539871374495222052323004289349439802362113439208314429664574301039380787342310207556382900492055115780230394598274521120635505105783808617159458219857911259512275370988509185503246565481134844077435969207546838373857418318393592056818146851397433384351345969683956928430148396258969962964903889686660733603918116473598223072109033633485801674338795626048824816612742676999555275774069413200065581719492079163342198833517967202346935294964181159992438700901921441456742070144582698224276756165795230501676620241939539246247382079441933201812742359254750774065656333488402427049265513526167364002109721892578121104303438948621587277792391949482410720021837600243897234784660040010288151345511363245374122795630491547089671407931885166551410858543859885883295342636289767527388541809961633058298288473632218958539660539232074932277727729939012334148232713016718795709363946624416864421896987668858000135957200527081255979146369616822563953294622410344140831157626608287996393437694627944814802660321814922900966963199449776678509581875005556548277189233625029208059585161084356579325742242010668628168646847731955991882420078097986653861673696490566644972870511034054561488496936567841886846307608550356268368694231363966545431158907755924090745711927709630939928176573270015778452732939390335917759298170569557909248507565714933753193857142578404632601682714179638324404707141992507110563368047407310778184774167127325008609051734120773690757070916133421195478987192384463930409977354174519205710408784893984828408849910752425538268891643804545990591831413848531309777364520433716518527685561557578100342311539408437303033502315360198345892062665602847825636232582240297559030423794567225251695304149266973924096297276158500525805941861400937238128246575346509817420013254783846339320847567526317149079849275459051693231946635896134648501187383221779286363913027826024818667257351539418830468314300612198188869064400972096336053923882310683262452249610362392123230463894224058523128418909237926275686056769748722336206336889591149847631264861978596843238524601328213387401417732175316040086523985910559476244260430320591128443548804182075997099266566774841410115628421128090780923132004903241190194004921158273475432057128624486663678536521791884513643943649165990551443355879945436699890099096833271046960912396406526150493046057962892423933506241541099551994824175408206833696905858040482299665295061099018364275643469797009777271013474225279833554847647038099672155495127444665788001468720436549690477897)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [314495450295464805155198433259108709618405316516195699750064532671498202334105399081910521491933150759614741016488840838153409803214494495,314495450295464805155198433259108709618405316516195699750064532671498202316004648084121722654444047006222342816353431040809808457275382746,570911811031784087796875900380322780,4722653366836945423611607140072548801502,2601955211282725276963593717456065227317717337201598986688007243638886919722611818615554237814938483843598128931536005392021808085340870777825,3541597960565960579615956545482227907424147190273012706698847052272332433629717906866507659325655850370121358793777186642812532964205627218780166959943403080619104185937001458015231]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5460793057716954798742967338673204115578910385376317747479330183920498007609047526424995042754418266810103644995523895262473040275729116607793800102227225098105968265072624660294471856171557461320972754888045225573316826334734744521997111367710656357726078971264037311067043380867206566895995714266993818884247087180856566716892085266388333696216445701185110951244141570736957065393141290094846430672817643350848526812038664693296997528652315292791578345490783027359641662663718515438329470771559304291437929852987646696549427426978517742443923299840062651764625574108063509702852385489813410557498578747030474253918712352041744023463440684546735291741179368342871943894520955277893736315879517184618037212474767114310131767894719682312030209416313135248123822112316175591631354933328451543120792850245086109674687180519989993731096667968207392593890723858119874910807019125730611813219469618599978333411190195820111959410608826086343669503391985105806241675786006422373817361678399625612388640238399390093234136769096939236318205692397470110695347899845837212806881896402938870884722541226705431503015327645483664452755071981076329414686569379158444988004137050274641466170273356603677242804343856507749829648571681248107182354256525568467816432513365400835424006781327107120147586564834046473109075926639426747164906316917012338603012685094823838439370738906674513693609830641568471815387182186603494821318668431502980012412035267979378364088335230098925378100565525386189255503947117271492681009356321096725714186516444336178688596172821056533225962839793534347382235444376751278331813731857708590704938834851668556614154040056914674428096587057725312487950681157600652278700113154418604294513466603732054720258728947547795778994824142179176247067993468782649678437286025738625149707340921717133958302189920900838824095985525087947582907144513681761806067853964459432206228752033724815005834864712270246593190113201575642925235210452222470949943609714231590224198045527965288842938970016642570726337409447932159004405380754631051832389848525926873197173275731075713243209651065078623191871515865850114858940223544957982124678856253203735189743663692960617485622209536800132595032030232047266730064511079357093304743368438775064266527492341124071491282309119201715419091864911483492277553575075433942588610492418290513494157719184246353233899952694904542996042949276558622627983111374297137719802424824431324354066431245218511993855648634697926015989037612631326028485371757267299726400051937231235513610758524800278224629172904664923932856466465784897332051030681413416918665911215406707093371952387019623403762888644937663075943947618872116021166008325458282622534484655768867258852429329548866006651183394589328630508712020471859601)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4686346986182329830994471227918888960661830537698691434395176788727502558063739449672591388240134301387017501866857790059688598604,570911811031785120832558426624695384,118693197253530557529,2967432401262328474184832146917868686908507,570911811031785120832488057880517730,297762730898504172587145648315885952099,3169280043742926342063968492645,169727544829688739338304339096919094338902325169313791712358,28200909084986630548559760850029813720127692814828062750179901966497484985262589834091261172843,1390408488750198207362532814366148187881846898567164432585170039,70581019603985004606720223255674,764470114718924011347581326964698837313934504643384020575425248078055185544,570977825789833797331625842996747471,8533845291507447745933614289,70581019604872646338391249362138,4763902791749539125270043696399,751348133574294689969554751514665679442608265607683445,93417811292459227365344067109869177439275089883204958794145919191454436673300758108879272086672218452156059457967109928911723333448871550354,2652263352625470174706633754856659980667585942800675606018426043590459398259113026327971861570070738160764921081450813084740738331073346379221,213353750458259624867289424996598160854,3564397495637361590960336335677099131661668894119368660307774404680316272475657214932819691866473053452998860455551414762001355045942833690165910862922158147877346159666213557476863]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21715077371311119089116406925739762233761488525685670221149225703221658950503835746419282510555153353900050382202964620046356156785713552099486411048069015313225099522426108633571299871506125311036990524880992196135806431043895007032240884834057228732972684478424110889508090291057978327277858964108199734568309427128890295762140971225675492876828053938932979965136813764726140386134782833086170644622595080432862827322845857343789761804392260034861464944128756910649231936948269924769517531808978404941853009674014188239368644508922262182995169042671199093823739112348877758373151536385461969528292610753884314350560295921578157848892330779637229972410012426269018011006348123119701059417368085159455612170532073272415195602308615123055471666899644419157595074249407438111502721536544086982082913402044938340217969008210166813131759959282678627723720607180851787903159338276976808822320534777669904108707770929315987167357407138195772761727471814608516343875710955375793367126928673797116057915233593862615410699625440830512376659861443745395552719113549119967835069728591258916020919698776256985287454874663768665461307599223534177094939397997986323676729912635433461498614937582639403998096882508715699633356317968866827362761039957664394407215533568584331047043369634448413202075031089155979008691767735460727907637600056753883465837635712954089991648240616834490027723363204930830853768961481678995884379859604293402277242852098080685890494516045099983048019601069257008271208830666162733122389183989303737509621722141370376552152506480931019596288245912629637877716121142538046344333497897881248145485108451150388833126057559386040402651640034029535850223663028809787125857860826802416685420815777927650278455609638359874602912045357711685693961476334796453597681353077489826868476420067106103414021144915323492659535720802526776551244698181771064665923001970993502761609891761011922549771726326390462304590417158056104992599450651351111959762880945360985340787275054547338335996033869586621201388869290512471054108384882980181321053995485495046922062034195894098966421757850566984535596270980797573958069888719169036001127451406294057116097454569744981434848852685155770130093798469247788346059396406773635137222567592614747626846847363923764415303923605971991553115368504936918160300410484123009367854075289237324856873627722979635423095047841740222282935017289630846521325579522884228600399651902601192805080701225412409195174507375142221869733547366920173287246037073778468352009302214435921343504572974724932022803724205821114951724300331296579736984898576830209320588425480747857946104666198544122670902443063106997237446189282929583760053923054700888974519676854554532723914243771185797146697020222971047511769919767147975079304455692457192693522175406522556833262758631002619327046424141861909092773849312967564068143099220160324816480111617)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [70581019604872646303198287339048,317868653718875396469029431593271702896078855727,4736712725743140097447671196215941439171,36347989610424589072672802137448132,196734100451948944288804873913742073542,1393934830928694497194470562658971675926224,9501211930951250987515362522512777601813847869,20742921001395237302918147754078120215822653091300140970212410358194309260399793259646673005810379146565957239399490355568457,112491940957224730096798499366592459399173288020011601360494413,169727556802310152353063703477496813782438629804833744461653,528804409455347000355622547974365014,550772566648874079226164017196015447,7880733741073656191928868696,49963293251956032347247901558290680629968532460450509769737011763783053374430224224,13364115483219860928190847738488077443898493451582880522081,25962128087993308903481781278220132,8615847119681118952646287205,291119349327285688964126331932235636582,271180767418438420582623331999615295336,12114131904622434874249428088745404909941162363805573259113,91502378253558674007511026851536985221540455978589593969249418379108205,8589250751613829999698681718,91513153019007539787221740366607942450246671254286475239800336409534334,1050918240397665323968698072262045245644672,8615833542823565050775150476,2480459036722801457340908011232821458259141770452877,169747532534712554903810371688010251121859073687205542207376,123125231877737226135,8369199392813455729671118751,8451637450077722649916710824,69909260629505039908664060518316,24015403003335005581428613681815472,6101535240999491938721075782336184732541136665875595900965004644419061335924657,2627252695973310730971179382241001377278595082950455942022145188625132574187200845166971142752914334837578307901079668287315121012455082401736,11419293828651806340417814676939904665444065225,11107083394542825270492648940867876836627980235,52312316710036066943184788072554335590803812180261200345037942474340133255312089040,69907498015659915682935819313109,69235817621356081910089396625369,70580937397031036222988394536925,70580937397474190655024633323487,69909257002873137187029310808032,70580937397621764607614309736422,4736714104946993145761260024629029117927,528804429267223776993679060678844392,3169281252668745956693143199725,11390221517997662921786554394566661754674257913076687487167470084095]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 183050116419962620031741555638598365769279555873575523599636290622217611516833565823588911224792931489457236115192494162932454377023892870246723486946608721290113278061488901152233760305633015118754960113718558566140828294562648574805253428912383453151687065865054634990449794816400568293539684646470538668889608578540829920754004990193092668224336517489396538801215603721621539851469406957885005811170734305951620563082101083355715003018141054468682790762388017570943967657785354995431890519745808262032242151305685001593081674641786674318535575851618680428907118426855486546923420273337963240384484060947993925128348602124645582111599839903760798512091240843779598016529720365063185330784431011060241312145632905665707701791758481963058711426603735845074051359286995132592981948626725144156202576698510523160515785129557912437510861775344703480489442055879917865319317517064274591092778993523957217547250113531561624076493213164178529939820377043915466628845647644414703462122189732646675505787952061260309720787136299896938011726516475690665870103958611422646495550475896224254776458612893521099508424034683763891995541303499269464152720390588032262628257365887869485447328613598603952227082210702496584062442999047594815340803523417988442138848951306100100798052868310056759614906833167133416637693281741367794510964447256940582965425689561714905089750955029170573266082708034006032604087724294817833378972672193566973681112114881655554191428120388143663872160104136251354152769220061249513326266506389023849764627306134390974842286497807050889317129628241695078441152074628722802254668477437801537784660115609985785936596361484875026129992325461348122364188925540502143059775958756321083844555538145618874198477722688130151961070238926172456791313959310525327154098821887045615160532977981178716539536834803652438524905047272594951311031188872790969080905172992373855732553676030099110048197458370128726441270228362706179828279768900851666027195638958413503595646072951497203131545263522656412483954101385914650268883663731471691169037076234589054963431025527622469359905567134735692471463079979448295736414270576042021672646018689318983931155907980492825693007766152546789433626217711282240924841294774009233670680677882512821943904740036315301896327009940691943387907841955479042502773629678721934867878162303042195288721904425166824076524143481418347150040514388717856402774264204317023045140093793633315880990804078885585151681993414524216613629641863265958546751020825429098719987390616223960921842162083306083016351761550085049197668326208727547115626818551316293735951890996731284595635077308235642361718135708027627293792014530114078833955826269218266026739858644198655327436517499239054846041359706173852289715409237495155024907818690089918461846305744439578951240884432016313260057945268581618705911065855115144322360024361595272418886917036820921638809471098250903308176921700700647727765751509533961900454877043611948074749279318100454076858105358246198700659118110016181634680)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2579199288339713026758921670122583612676315926241283,896850608443695929128873394165444368976815542605338932625924595716,3169205088866370713557492834309,1807715524806556623569712538094175615590407,35537267702999088503080713903087625,36961719940942537676195388372331602817163277,766329988865945770550812993391944846156845737807978512,8507037007568299095548764193,1390407900146198356336613260520079419589337682110453800283250727,523859190958857081811166617029294870437107956327817264,578199712603116866558250497722916934,559496259104379216968107783702598391544591168555710265973696208973,3442486681920069519615784455109480689127248054880439953477722566292169157250347955470311508,4391782523769341850012572202954376978519,38433064346607223384994553680562180223672410,70581019603987148333339675500638,21332282148376205239172555490542454286806323231849849006,4736724327786591513478630894235364532399,38385009171417404344556238777105925269797187038329914993411764517493560345173064257323330986507827313326789755769525721396107037221274,177985746171061813680705833666841246418583403382526994808881732447257523126064063508827046896347784916775763414903507360935668054832302237294780326399]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14057827548485030364189843082836281606908411529591061706033538040855797882703016355126269786106212664230561740907136219447897386542879849181606261186085034293803532215698602071865822241883176895953631606068661222966055552829604591099436914897507740866630465923547202107171233281532367300668396752559382655324609103966099014818218027350659469989408494246899073899685044924107567527945321461703089137795250236990934324710310411232079136783880489906162734552381651304297617037135725377581864720909046808608424547238324223415915818918961953630260175849852801321167713139787289583008992822381484933020305803324431200687912269816287206062437469917078063592172757809680536496712801856636975908961217052368174060736634383291696548715333250465233958458714633518221278384745342878838380802154055444773432935370259526681569629895816827655036819386853842831964839955861653058130168881542783710714919493713355737280346462453658495583802863632832733934675487340435044177899519742413346992511760165184307021007354512216616198967441150549322953866117401260938047380932629567634975089330218885370005160969529861224350900601818312460348932046628562000359125897295768753399835816587628976990608432825828471012816403389854559391203063974045741717342076621064119845857973327511719919770185707430026048557369252529203309880459528617227794292213949450891693363905803702299255912108637485950055495958497354979482886182196410459025412284068734776410828366101157009263539128724933033284904823601322972024806268310776380250662445329118204904143338476509498339822251296144348520126193832791436030164911921033728488256278054596016712084709895603277336618813527052298488777549748822596101605556036803939988913524933604998023347971127002631496810632024239071625698992703839239644739478417862893525712748590419181874137814185054270808340629188293366662658194382496724279030469290724233870053729467072147373778177210833448507406821116797795731225392513644802490984479987977961158702780677505890956156159610855365963518441104115657665954747080778494552753619179761583769336739622898702364035090711940662989853376980306354672964448156282261796328071611295510506124692004594135372044759993055891478199356257384034003366467462295867519107500995265068649196327311775747349114123661634417687428457331628364416343561714726161168859192859831215594973041199917483642274891973940750258142723510197969216845504611139347772294267976102299004812369834016164013987814719448621461688757568268485199759443664828850940084621396060454979455909174861522815428529485459361025038610595060838484566169417449277252205947637941858132983982692599408111155423210536233280764184619288051194089137712920052395547413921576026630367960859569258922314189768066049081125880564620270972948275007645212327114819923276142426834808236028585558285282189646047865275521031407781822670021505852727238953619192841074603730495016490663810)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [40242836255903469238386615511425544,1508699382626204477848403088846902719406072000389325368,4685670064870288616278837741345938076532119493108818440674585625231009094808246844676405016881309092553656832569118969146741203644,8615837084598515163938792125,554506273035526762797588609878532799,4762839094442987074771991005460831319839335780227283677218486688234977463073687808018055408172197040203719202083610870931729261252,559878120757253355600389289494291151,544464754389717305184439540447228176215041454660198845681974957273490336336983236144176907647344122541313394825749328679772896,4414224618741780046776278282787673522722935172835440257935265860299701809202827196570976687924534947682473874993014375713723228898,579418088739501699854022062359460944945968352271935215151650762323624542548603198554683787149344068227629780161572438750110447,4601143073355558255924246935057416069873,570896480361783624690214555511235316,37212167762996407835445112244949167908135671,36348613619248818948144110744543992,36348544258338844324355649970381562,4823762012526714858798968854420135837317428442025471758906491481948101684989546801536597907576147360951253582666756846650375906048,36659106227053290141244281139131803381837331503068339853163738226624860669016513111819396375397146776858290914917946006706914282545925,334986226591504511008185324701949403916,1484768754816504719983741172768680247706303097623520014,29856964829951874786206165306417936,69909253371225737901083247813478,29856974723800339790471362243765102,11403541427692081851591365826814581469440299582959109357362728045178864445449763137934723747216183828603066320599701064472147797708219277,2492986822015878385748065862236260346759789688293554578589454682623456970825015208983262202295557342543275031022627345393134513370509837706189,20629851660578069674894864303821064472654314688515042218432312641940757710653812428758714233098255239653262503793096910260972238675872646055437272,11403613522519747385079719764527695265139682373671631509262449783560905152056845929608264522763025314288848066673383958459847578870719453,232368801368982384158860989215540175024628538212989768122522293631492607913372163011418357992197117517485643638195798894946413926229933764720127176401866063342659660079557896643596106441727]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1896003783755688368961718702750650876214893500631441599257358237240088415946172880502514645683203487751848877604939120510335100915450077861100667501301515884069029322605929685506461279037261838167485690015544611974285034381728334289783114294019733019801156362328553301983573838094335152742376534084700089486713053494814435989367037759275397848571516012334790172764193438673485533686405699127643249191187822867811215586043468305171513758327273857595050513316009943798730937363385212213663050248724041879772624244323479105952474804164675829495005797504456184329097580293232064351048829183759349454606507821672848701581370188897050486243906277455082656317999841312861714325827502321279324008668362874678903237360904440378935988316685949671258088617127027293875906910220733715386706394122911263791698386673166610392272989643615643150674341653588385042614163378271243240318029611557075590417416368038426250468664642838611133494762749789751360700143356712975995337442878372794329759220111071745100193461443422806669023529390681744625194089163515674560292973772786584009559915454717505364663362535644776202059744408703889734211456744832182770604141848908704700681409696472109405391668249163907418693744185362605196682772616108767445102097970340828113654832527154296681952714171274895353844082886171833891311604405608255859082806831781934465142012434431236321588398697642963187598622357479815584514449014291539713498443284159901790537771766345706549805858568796746255127300920833344406059050166203359357316278406879107806434575556863509716028077212160365303213476177296349687654560555933479117116312845091362726634651063222460575281375290274497327259927373753194803538331036144776309393295597293153903548041686126962616752635119291771577922188908076606973424283481325028981523534963969585107161646254539101758835288724288368239628797546294239012044646309321660764931452835719330008731301784848795113435386806921133305160806135677858326256113910711135864723755468955119267677463089861434667788446485030607079957843358734342250309059246644020721095331366792289033307611563654353955374906064503593209863741752097602680469908114926052266270490791333127917452844300502993660386289802071403675184126570695108943769754722146085691689073829908533643705387178063964275250529366023871445304438286487371196791157319299626136599499391719891401552625898527617717903514334126171366296077769100491022789394698515856403358645590339924539587133701297265069141526687064311726481983038481355329460212399297022994240780430219231426788712274898858155158366973640478579779348236772228020152222350681105822440456790935599558715036017372150664560741000290043268134971486830525516079220012359311925576466377815317442028408083359562709034557203153090667033617559368113051164807133148071835473040254784427687152740759097011199041945924870708585338608091642858064830974370434127911197186896257041720795993419195716587668166153222510712)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2931567749430542671314674820155,297767842154857184857697456816582468668,21726826342336205922723406171999488951297873624428385523173907357994836458288202750394250100330230421052302299448626955353455851144264975986566215,38644596311984993306193232948451290958263713399389307032797816988169691101488338126801765733451977392426208527285963150465483445216329,202828481168863682521862383128355136799603894468372942488876744438067367034109569327701788437077709034755007287538072166822758911434966541386,206177754010417839073513667235103061693905473858420104110653851275891752873736106958388876798766731544859000987099746714740486355739622876235,1661572035295557980846387144087905461615441548086608426572310845355465813435702581743920778867556405820415847904422831046405726131533669277475916,1670717783001561864336762917222065128526814394207697209240843531760618269701776113834116988153875229954673153366692577011919733872781584175834189,1682912113276233708990597281400944684408644855702482252798887113634154878056540823287711933868966995467016227316385571632605077527778804040311886,205433471156739137617591159655825745050727345105076290416925605311930778242707987484902857162835837653724780164974930148536546923671921468495,4823762012526696385651399520247217621102781390882211614936735806761424507997611456802688547956099813098479078959172418516230972496,39017177862751398093149882491454286835713193157347248078562416863207301694786464580480794950421281718270409742306639072617050373465169,313496019307292214295579342957017344194446938826777973381626458807960021505233433811582982984222217687811619027663244633009801940175004754,4671454717317447738163915754086762308340979650510158409692569409742920457609545080852501109929994992801470893184260340932698809430,4414224618741761573628708948615302152572438904166507519524585786205721094112998398910917519525702566961993890558079856960757408855,319665597566037973105169615542962515699768549139115241482876350124075078100429345051893711267722236040676891941323150344419067583793308760,570911811031785120832593610996786268,2989183882505584794478062296932557248570463,29856974723800044570451415052887136,3169280052007283877461758485604,571981209090611403115813015144092270747898799588587051434698463376787477397194695914150408531897271273094379026290925969187941,575617016918957770410048549338272511466955025344890598140764031750796709248994408316188949189315705339756130692428554439861350,1508733727914708989287895327388616646066744355712607335,313496024868200792714156997116361221815402169229690711287290979895666120856752540307022881376796125792133595173216497968088308636971017333,536331471165348278983293135086527607,205433652999538821684510464859072440429301683878351544932747128271082231539375054493242641749569082308253004422684767943304796524687728419998,6369132329543524388225936695675993755578544167820739593691445777765206756274301057934544576071255940947680678229178098627077555840806945822615905473,1038482426398829167846594,536106215561946001923035926271993028,362235157135993127840170233060392805573,4437010450491282843585693623494,24015393121575798863379501210182855,91717301461705894771674126523603128642096358925512,291119349317379750798204060474693231817,36348613582981044359705234965570762,29856974733472189069246165207655627,170158060416100402489559379460521075916,128285918017289500638190696432440452301,38944762012251705233224636356895951,1393962083348150193603015755314243567002832,93546141218987520819191039232415142353119843460305,63947655146344858619527174930333846488904779343058,4580747261503900357601042666572299370996067794467104737285420386534128105546353152620601342148972899870910004120130882758382822612,126764632968600560853,69017936546041208619382311560406,27423036036832064224478404014089432,26773998929514030035176186486007001,29856964820279730287415812662142173,165362955627686440689969849265161775354627511025486430053603,4331965722258202630602662773142931481828,176312422495169856369604751423770619223393292746955857396314265970534569845858282699667365767127599512411238192130469855952817598329654584613275804902,4912451969686253803995791795433,8533844848983805534306936043,323717199973947152854136582321614653865917657737230272383049401878035510055404351756932897585312921976005986069643239511844028521512019186,39143768241303865544883666614369228475150817951620326998574208546950829518918296660906220755963567839016379594194051209351816638735608,201066372597242119034946770366085147770889597000021333725992384841075533284089108399447546719861251279004170838020956891012769040,4823762012607420017990733846466686381202547599001726334867222333085726776954793101155067069210976631807821611128039022431521842453,40891873363220322565889516012086550,4823762012526696385651399520247217621102781390882211618555680347641897734579166284910668874441976467854595923070778941285997847835,40242836246231619959664582663251228,323717188881915690887317236557334351430077382333462862126210604349024130599605522885961511252090499182536148561583176994280338666888996131,308777484752366908594428822798686477779825960228,11403613522518507673131837387075212372855971607525196177857932682534895762006308468388655257758958825269820404260226222559836866535859495,4331966939410756416362270932292633470253,316585083893671599324908543924462498770556605147110512125069716035437519685503127674244669812738214819025588106778966070823078608215582000,93418401982032525337311023746690322070513849872349155755206857256705795451235401951027149765080116298225127247531164436252710850271564113204,323717205519965445807741220367768077146209424981745281221716149156384364613300358391517479300722536338103698916582037113727210494904870198,39516259085523408766175154194920200876434356794965346886245684139136469873663700675309025096541669960662188240951813137856032965502264,319628721047598008170859982337309257067797341686400003097872154783750117637888172805149858236247803881808053233909533583550844409909191993,36722161153980922201277072979485267897460026,300827944157460410707035165669212343557439989052,21038361724870503410903033823716170416843696106889135739948100794645858935172454817592677164820092017761337027228599894588867357436121988003374399,4333296491816156267204589899934207157575,6297455139688058971554462319437486204913654712551487833229722391966965816518302583777473698701431052236452392330788061508324707450892456988151340605052589866812025447760,300276640008487041893755629009584325698233182677584605175282953050541008244972939633432905787097629835979673242922218102508276474125067610,1655301149071541764606493035640075980241341581257778525,39027224729773675872052289501282507574058182024643350531998500982740405826397248557298262211983370434007734085897843018084301888660853,169926091707460606776231285750294041308735614733125496543319530077040367690109535926173415100729774921869838953926708281882027439,6319184352738105065419416626512928182711233442975445029040190602021493411453267013472126580499026538981058050884043871391583016150531109473526851054,4777731363459225822652452986486152508016673480056260397778667748602142694679834602937090495525292742222067908680638073304709703152,2667478171753067307459140362617063895582375597893360014976624669188932891499738615906550323708910291634831728772970221223651919898097,235900885352402369565694161754427827853646483015264764298167207640013292091110333622192225998337293411071686167000317478012918404948424105675075907867831886557017646591]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 108469062958536984779056752659633239492908275770790604059789800937410303161784877950930198422691060863094990488237255905349385517306747907264265228786901336419492826232853118456212808894702822524923788556321985275914369333638571875456122923292641412693894310587375485624489279612084242081716488759313795645653782157505502151293058570792525122144762823768691030075970459932494176743949563772989724313391970591341267105897130968568763042174942532009119721666513040298043639929607474767187626371874050634124784937889749073433629705041587539824954863118316854795702114256407219164661814437229056872834144877429425657083527716372028528707548355631610278766102443418915375631757748772953068773541689289730564875825263558476351024773551136855666023540026580079876599436119716639151284154791784315873242877219117008438340876721373629672170702226330314354164448243023299835682783621460858891741746876494565377252485363603096261389533123753527090700077647662826093670970766927709767495256279926448686829595753400791598722701479172093181389090252162859117052566593311587449691226208286756676942489644635407446076978916513408075857600164112104571549198489708279958962703517505970917042799929913235164391236234821340005293910985474774963065646179254377294581442217480813196105284722473948509001106036013667392381717435980258914557027307474801727362560501975138510335208063087343655248517160540309761525317864484078665989876928414904069716565185336257969554667970465988488266151951244576366817218790366948015692356128398609618892068259891774034458982985609650922281686385541874730556371353448606797487176361893948967560015296638301978079639487589926834675040160953764074945385373449621231104725504272591952716751435527569930689198041570104520596795313236356177010428384511657535849315417012273433424055039947950066822072938774534122539694120935051511810702146355072395446639826594492480924081704700286896338730531497514977556016975522841177391073195694426257603247029854512903944958130938271546929859459731152588685404886310268457813172172486163112595740705563845766180574648505876986130996463349939976416508914772284884705523108034063596543901800964671006258632343624679604127641618010519059762535007863602366921078640786202488096096070155060112063614989496309343342006952346165535524586500094901272973306653606449781087642503994636058663974129526545849596907947239777127979514439703348471663676029559129888015711472610206407530556884074018720161175611528736431521218121534393973197994643673973232389151043683825727291904042785391204771769136578461454133781667367972707563858017585183799554778204046124573693156170057982134902416985126747323685991710643150826997053549878696434310565053722474995369954739900237197352488534457333113855242569645434545086519407989555492369611272484718432426762467743593865109049925409505919653473950996656258879116205639685583333081740684993370605732759416485502295187848907984287458288812936695503579068526045855528786973674062261458241306482376805413295723459588623807841594994893842095746945118700488826324814975306929577865641282585098127130605034581429802667918732779075034853)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6394106309758213941599873786935972121651613154291805057487459920483013257376266316593724711142231572570088844608443231723309126772575681557838276101,69691375927707477293315879183897,1392044698161444118954279398542437575620383770206254310107260574423959659931883067965797259638095721341197538093183693906519823328797,3000198536369909055522625464042598588838569436810007397169687960532164433117056080673762721498497333680690636800213513518509256189473,4824311515542867529519044412919983570379593202540047005682579166948714836552548761337336832406507479718359785787778771346408973858,177966327315993369410035935498297006084196956711412325440291579402907407697937333671315596527229373258475693674733438397020746459311027685218574247460,323717222155305862900628177265968526823159915072189430260002206477357971154564844131182379155815227135248011463827551513077471160924481065,4824302178127308367257584217116257607488655626323900135210356771284481585570747548439577051608910018739961313561908917891472926259,2382254761330342204701780135732586274892537961489973,1392033864445356616582088226800416890249400976423857292154864786436232197304282399963623441658469596679236157469828605171907262785099,1393966071032206892333433952576040139662931,11010178381725551038460144660317675635588444486701069477460,35981706056431666090245323666753498179020373,4823762012526696385651399520247217621102781390882211614936735806736741939637793366170364010217739555523738040974668720566001837657,323717222155306524097842079567772929039988445556410288904206624639006578132536578911607427867405472456578479638934730156934447599892670044,24309140885626566414948165253199162035877815901,323717188876499659274468927625585554816794478295475898948106658481258380507763734557756815608017612040139473116422725546887920953191409249,297767842471780714951893359481869805159,37641933693393025959726598388480923339662717745087745961043033209883617578635808297646214173298103341810834835423216240380763013490352,4595499056217553399028769801498811473014467789917425159759449931304993029821789651662008896915890558672314556284936392545679812273,1392042666323060026081629282433579942883146778826531490564961962660556862737287909443006681006935639057767438124740129889972109026994,24759336080183554944902573082110998850517686688569782598948336986185124333664821876773801745023943687746513796830759315703749541326071475,37525481566239951745474806541845533627188147412957865116155807885114175024124123810840966189816617999572631515329810750490481396917940,25122755442331358390177234986055001117694507368913441629089082085775443977721520838436897270380825470526895057633892404670516842140378805,38640094783359383319061845263982954489996681155353529999884667848758416563075509177141186654635180156539558094006922359634055716251318,1673765248691580825870131673735694833495975398292495190052196335184157843498716023100573678098168403495621695386322631074243178312387517294421687,1685959578966252670523966037914574389377805859787280233610239917057694451853480732554168623813260169007964769336015625694928521967384737158899384,4626639419739355639779597675914311218387664449317823555156291882103984463429558570229796085052074226595630035509799167885318399673,169926009045179137525287935917468977367922807124381918020457085488279817938559963785425470993528119898624917541897015804456707770,4716808445224209114040808759540274663841526838998971815585250594289106890134685929666875691279842979064294431058873143499237205691,4580747261503900356699092222369442462525222574949614410228190355213145980286665534463491253432733181369205949974877733679624464060,24577626399109653222265242130138997716929276348397953083877964436389964511636472395942253982345502796356323166429192771220365890918917821,24941045761257456667539904034082999984106097028741612114018709535980284155693171357605349507702384579136704427232325860187133191733225150,25486174804479161835451896889999003384871328049257100659229827185365763621778219800099992795737707253307276318437025493637284142954686143,1392034543267517290710886692866408786401162155893764067682873700859545527510904174998494180089986570743367673262040121340057622783680,3022379892600531609485177378187378609622239543541464536598446055507604418898858695655667047690240157631297803776029878417760612099777,39516258406618696798645042908775010546267149192394358308824519469789962881524966008694414888430328574360265745924568017151598360897218,308397479019809179343109742344575149008103114012719863627922431280955132523893300717098959672736401905121252297833260627201523731847554755,308397479019809179343108511031881511680627730292716734139991022539102930478684927332930076993931042617289645602012795473587748524722857668,2543518739845694719291680485562897387710351649633784276320654300251284405446580667796785287293732602876445072905858385229566584582359950141125,308362720816275668601558812480773817367745150472515878502464916316108871114673885294266531919679628417294569773962204998178810142444857031,169927331187402088492354320591496602754435292991906054570605688793531507200968104009946837330499349388028928187449255200678848200,323717188881915029770798644148199645020198938653750190110950050229638223438651666799564678153017562052061620729894192755796912304419874507,23238612482852622938003934053403255117115991757,177966007214823295777109424906833884245568050139265778793428573727630487904789371504082429905101604882752677479712586669994737519275392732593783940829,2967432401262328458466435182585465026750175,39516258406618696804801606376961647923185749208041797965858277406379101582712411218821236871824501696604671294033125054937149544179433,29856964829951874786206165037917930,36348613619257083251618719209006827,2459866234949540064441795412570749121914319265484853874692024541825313844115539292033674467908336397563605472838155997902318463223999624226567,323717222155306523956622826734507840888229598397489318050938021609954013184193148582452995680748751049606535989786262193055942468383647506,190366074904532709244760587317419008399210935592735,40242836246231619887554211526125345,4823762012526696385651399520247217621102781390882211614936735806720286693197325773375029875646904507828585367042958699083411334982,36348613544294089912403003083106119,196734181878692968323995854476166866760,11943056680354585994769319267136220761287588714850609810176554450833372146905791936315036613774154066016847540203779093960903675581282152896149353603474237285,323717199973947152854141508474266289014761083461262300505672410178901783064939505422610640400359572158223472994593011246176838243860981631,11010205320123730321662732990636512262117062784849701611394,39516441177356347852893227093703290351413903768005697465641402309630409624183692819259192566622668050919703655869988572913838621566921,323717188867020364113971321813935773712990086382447667116463635384461956832980359979082665160279925393503974256273309067713938049510516687,177986301114247863108288538361174182825396722173938859550738827326934856446967307658564708653862378141539986131206838261929374347652862318514909849599]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1657946208895962222495755894182565167014194686037617513170357809704645626906919803606655133131194436589666136104758802257200382855498339403134683182724697522512776392888056892298173313350936780281504534780386114077195677144343886815557041566170291216866336274956337791586310368493094833674117261908813797427451587073721254045082155915443761930381721433022015825901986277842404689867190153205361061264487473746735941608266448976084013975707458291894984274959287162088907802990570037228487029087602970047264542703701195073022032319950631376330068186862382622493994080753238431970238532065486214571701363203602854694266855898693038308775831035109239542750377865302052343182717954164676931204359334968026113284073670950039182631520177201239232502458086211082071004423181636454517517258748808645026320957417972356077831921511255467212603741698020008692299573524212124797871254121010705444986691634409357740458945169016909187044073512280468369686047082355472106574951892574322375663702014980830616744291216048460838962965405191854688359399319778837743737179512928587366336944286695912643811078045179328106781862006647326383003415995623225096775534962714574240840032564249642932851342294434880847264784828766534845130732678875390914479532242231868487366113833423743989898307512635859465097351012793140304496044836843572542310839587215188996580499587762629686837027503414591868042494563307632001667303783172645561553559987203546339864316495402686528433887478960042274883942523856681860872892766781040283658705072747498493877824429802320041886905798970861680116179836195509014911526502181216961727405381639818720328039958829038262432613208827212547712547242546537143725158103466232666897621927333473717572003870267542547865781006982487215401343849065426847157808969234583676587296576884019407716019577000299192716420776935894594727599142435475189352062210663057996469869114100287478930976572074231665358004218589008046435363251870983818164705299554445398519006954747777965206617359888098382187455427268484856715000376076768985108116950726293305222651600946418283231723892064432562934564066269901424199719382964066712276587841680631168927229567826995714740309446761311687570173578036920545546397533171110864217683849792562335510267349468015914317240518838241925380590112741065367495285328278623136736581608183624761575439546109065400179411498776557692684652743346113847930565257426357650127646074507427054462037904720241988447086291523888665728737648304371128773499539574436403548784606000191619775631720460806790311148912869329239602478907290453342674331441752550652645550913563243906147499289625933659922243524079945041743603275992554228484219152511582497826212768392283014257042213688998712532273012109634174571287665031047543966564317191253756639829110116216172616890674225221727051388873582586792571109134197082028399428567809309807841556686111255250609362010460922144169784928521230337276459633419450946401380897566149681107759586703814145995017667175395180161653637576831335410298838372325432964463387788298436941697140874307205606506782298929)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [588838136294762742389086855498927932263523119004176222526457007656284825073720635232692733398110011036707954932929021605947880,169926008843412544705917457977810697883955850939720232064745733005711826765413739500262742476016929347169946485042301044906895850,2510022013817169527937209096807706318273016948565355046744795355563363277249389878641139663749475511524373411213692405347000348957449046305262,313496019321508057872448778099774581255850857019084779888241594303660483449557008502790116502355261911363397769806074628606581969017481720,21452395112537940083914155976626642682223422678649760583756603467338348388333414150223424756637207685057035732128896915304844547386829937242647039]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 564266476193571409352479336572565556549518690713130465535178154973228598869344420221499836755406757037981243569031178048303224191063222239152771187933668643193955397345401402171902204346417261857975505590043759870380149244818596120935957401992409515728332338125777444387573327200346951539294482492255713455562197641025907422675225030568761999733399918293051235263775903421321162666457597826120324649395696970812735055238782696063157985088682131235248313743095938105888090279572805685685116945903388172830485500354072145398000411615940193420356953898782499646012865352435269131912500753764657298624747952526312688128495297149051179942220419699678460933272209276376570737755835383812317846253734237486561114961679276483518869687565654966337094265736672257605558887047289763177475621031345403059121824078775385435235456540241982412121089930006797136566378452117875789603826564827289127450280127952175260245977505423803295893867038184408420094484346905165808001151579904353405157855209276071850232724367172925366602513803601830167611163171970083809893318088173765310655485475276810063387741564652282724683094101298856203896739696489598348345358492710794291991163656807392347547915934247893468946717110749515495365353903002459737690205140877997278614521915315818074584352201057227894581071820203808800913232928106511330987276352557616770072814080320497928447910321006607076578499032156472600494293158449302826445435444408771020665995872952166917135844846147532710832295853535412498574918719456737548179063698587921326635377447649058229169779842120101992917969376977637257915902047531905041400746452280050593361667147671149810355867454135466110009649786571280597771793743929278148315474982467940136399287115486639388152609726908753671558827269306568064281696864829328207673621420535316999352966812398492177787953956955647951703648694649345747115634553715446284633970162314300976210031282655979559249958933084251899356540817686245389078831397789455685028050193186509675090540938543078142590133562289143374169983260386203928374979316688547326473995348555773021394915230340341412748893197267169703137093094772544003546176060283968830145337465612368371570433898451424049212939156225488434534187499757927768507983485715475162081695071384944384445385597398636765770141398850274465766207418163196074336972246236725020597938123322374737908819022766531799732968545740705903547083512172503284025649613117799697948986167964084902558207729020183354082411927557280950935021914944595704884702019656535494940569968136241310779461045937638325128264129378038506848799804127925932294792883281459738943288664913093816386376970666536344449502725493896674549235956668833173517437464892518124954881465831769215933366070551409733712801228584196747292194187961240687581100526816418706751954034685046851211446883687720657952884579668961)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [38268557044347194127878337763307781273736198587253170578811823584956057307829555343653830084217225453074507671738094281008973179103746,313496035959558473909391354319343013381861343347079870999007683279192671967699208819814525184553857835298515522343768291002953316725533195,2568159662857417130461372093940390110198837385321053452928856602083133740482677667813804588265749769430585154922697148739043621688262483094029,4671454717478842049482428452922683407751177281119559247969952485430461787545842205264969762457842647468940903109845614802369620495,7563002277605239155695481246448239157728327200477345366231433614895639,40242836246231324685605844165339672,38268557045999834049853959260687569543818126186824182286237905601303334999167324640059356200839182616665431935447117419248745279760926,21038456249201817301197158428922214052384490399388134321494738614613118245937364613990597923196950852360235913107860554468747114853535181835446831,362233777308130038105880238570134940209,313532152754315186931800699696236801257032127528861828740276406388683321040368539578986283718340386065422803284508275588926923890657176117,3066742607706464647238432005133667948877222536747477601801173728797438359823748705624306638187906390880856063151412335567024198625847,40891873370475058345429379814435385,319628721052337201043113373324270406900497781367309814820628457379954175432309797223246878813386813480101677075392520931459739993512192571,36348613544294089912403001204058684,36348613544294089948449396315564605,294727530658701816853314156280345896836409698879,297767842154857184562459473043316910657,37641933693393025952338722226656960127831824268599254886247254731083162839457788378719234847333955229162207025866720407337771880000068,39516260439448906958952785689424814104761892697966953274135270899055168887446102733121630316607980123015399789121012566609642184092229,38803245693227757678422256947869334532696663,4437086614293694133112160037464,69691372300930018442830211558172,11403657885233613606169590641573720499407593593492241248671069121046288765359247289439661084151400165654931946454654239786657176392674077,8589247504806682855256206110,39394261618982092912353703970817905193483153563648810934706101904024717014794624026227187914845250763422914732093655251176237211691807,11449101955737502082500259348093685395623001771840089923864802131138708408847854438157617425234897632206081103597652509086798769813564192,69691375925493147428529279970082,38313243082525698025324901408893797280099107,38313243082525698008399644209923057177963300,38313243082525767351176026633343068502338341,1392033864445296095100570564866907267465167980302350221099712671831331855436158552732483569021724266119655520789658567658992304237351,11539962343646340625517695657662024825319576986869650780438277780130938799648160147908156706629462937784231354111557947415928847783275304,11676239052341430263361927486418822500717447866028428381060044042285808830840445518861945350304213094814052679930545817793125947808000809,975640957345266708911905054491013539811946183241394946138748281808571058874199752442157007780808425375263487137685755251025152698642117320354602,1408686809526929336129429648057658456403965631000123847441744982720623593094482022069318479801114900149697856048097136089092044466988,20742921001393132898671566608434737096702506520634518414830519041056403672699690599372686668214155563791848152977526294162429,570911791224741243513593725497486335]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2457145310757103741008389578587648390002348993788556013046699954263815855676910940785203513499623561446870260687474225909995755449333963888955335901664980746916871982611679511213989729505050736009714454412532312074812214197806677695518670535168681443026628200681307537110191475681635587029624340622843943641786544077652590750379905578556434071142220737536437298155702373556980304604800168961745000623331844466687118514831816570241274718860030767577425345723757807025139522009980554794947979896453626552708211917500714363776238599533898498356486767123666609710979633915473788622162129563072574726084362352852075658698483821365564044083614243044589739807165561466120399508001617897660543062423167529901408536647729745962104547524200207604740075809661456500196998479255922904295061417684702433492582122390649741595089595051620519922538384447344431850917080388138486939331345275178224741242162201611128309868405431831600735895079200057412189327438630518029861762808743709211449874876814197377334253016933425898366045561190776675194172157493275092261395805430968707129531830149104206237019792605592052731084947052708405825832915382455646263468576655052228522084397658545358153534836504766930704374255582127176314245802649891836985892677091752130351094930202197023740017941020617159685064668480677897912102856674823308217465025772983612681289683493031116500813574553322213069152616178068375189811929822340938718330363296021506906675900160851407641395717702225247665528676695889859433125279776670740906472889334589961722104599095980701805696159548053749575980642759114874282155124697128037035807383534721294622773923461708551313262264186577686940650920911731196490545597865523758823928098465684552777992431593861945865090838437919552828536256084479566684237129775006332376934340308858986350670392805022139281537412934290681885864306467501005489023077950943343095297599396935512532980955684167337707585730992052048147311913059906801352159362325973620828267573553069989808595823454908521717411553007482480984883328932081991870419010973458795725919202372777531390523938302379129662133566657343715508323454244989235538707269431605293585432560425097234232488348984193813730788963724281247769610996489701048840662475663616492361094209907046845102166902310793497088032342976951093606452162103180326189705640801120695563606670518470993001223333351805538809022058522127823736463862361046349020996497265389259896507701464496635003687770689058471322297747411321884454025735932960054396097038949639933116208188174861895603085358223749510925508342817291430561262822389701001642931845131760543064902010958231002290756779413145364258855502284820143141032673493396448573248159120942321656300112763699376700608199916896124666767683424078973474225582432112135907372744266602689884457320582473675645118629225692906935217770156967548303072204664135997598866367291487027627854559930222737029636920437017562870875212836029188220548260279076154037386646996)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2618770760625307348355998705427357013181022413113109844152372650813632775541336556435613455881308447616196284308554771547403519506866744962052,300276640008488777397680104073577773670634704898355794026163871519209780227924484588780842770521978225715788878001934199363182514619395089,113146753037957345433979034867689394696485467450808455283850733762844349969608198236077467523993582525911773105373903018617079130475594357331736634960920,4437086614293658086717048532181,20743082420334162448891210910791194816866771778441023790477173259237456334777384387883423500062398116502024726950448914869466,4671454717327538345688273652747531893766625804108053049171365170225540340873538633662420473710011865050182827049148163319591447772,4473116772889347240812137179576778812904521038088101999229140976945291674346860344037472119615723203055698895960958558195807268061,271180036964455537027206124799605353695,24544234936186782108758150679453753390001171508791666714598679790170181529624362652665593636508051008682906568068457373478112,26527402842557527905613896603552066509486385557684510372452626175993398903333296690141161267827196863225680204143527448390881,27518986795742900804041769565601223069228992582130932201379599368905007590187763708878945083486769790497067022181062485847266,28180042764533149402993684873633994109057397265095213420664248164179413381424075054704134293926485075344658234206085844151523,30493738655299019499325388451748692748456813655470197688160518947639833650751164765092296530465488572311227476293667598216420,40891843652658051479112226904386794,306398672527996260394097870560189499210061591188435103512030673377797361753696498328336445386255307508792572167995875522658771781732642027,38268559077094540272142499306560426438215496014047835815308555087778589298933571202753641833861117312871573744188380959286603813072115,4671454717398146740792212559495935933626083160046755941944039250654503682653946967076943475125666230178936595877473640678221262068,38645640124400264870756623589731028927485481629075293340461090824266923497028889724792792720069345599286677140137868305017485765225728,560908521613374739083368433734543355830773021148935341011680596055941180393986480871578489257032040251897226224871784717593866,38645640123739208901966374990779113619452710589246888657489572599404942439540510746993438380003327014805359320037810993991967836318992,316585083884869721500456081949034729219644980530702364064261204860134933218241172726701381417199392428912991485796239652377678143553645843,39017177862751398093149882491454286835713193157347248078556084483327135965349238042238132330460556015984007523960731235991617624190228,564544329441721106377603967928723596549829246905238887717746164429950412245786193273617029914450474318558977891009413188267285,20742921001394034849115767551465440801757096950742124620747369298420507127422368768625814326287325732678784237823538004864495,39017177861677151883124969687197389429857143307330688167497558201848382977238439077255763745779444921699355136476512204409371726294512,319674148463126050785290708132558748490647956313621973668474879993187146551788292198140983699708205783587532360866803916858018021331021302,11214092177542864802672232244268047118746713190762975003434871702636900577243693252041508865246842204953532125666947120511074796137906618169164934648,3495998843357702762079228028309884712351458111661026868726221422546409157764540513593249049686997176136327080829794406251187540753269398198445339970239622038981054545062366233603583]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 48551211707745969550553023333271623302578144510265810350939361056257569158058446618861988905434208975836449395212298802534046917993463584237987046604077147421560865253349299969311206157330410674473650270251975790869856413518924485671253928948016507119223388189195619356460938439130725096229433417007463496512703094572286664345413309642316785322820759819442228434333208842747061556656817086427606891313520158872779413128626070595873683888302347934776134014974127469558070171408036325139108141856897112533142664395495902927088736210706463848689360563369489446712491566846793179048861025739054476402717203362382781544910970044415242598345977324591961387235891576423191547547800538729399857610115980306823808135367241922778475771491487602128231029995904131873004134062583781974282271613365471847721578497438210952090200889798776926379473843332573368906284492032849191354715243126604643863969559737078309661681135110608107997207681380696473968057990367548934614526912848232958746809921428647449504940418357047917981948954705177185443289397530640728873358937789057223618477868693032393044587353262544830717629493706533577911963581863762144131087072764617306342624356667615085352303879205573449111683862771077320810923437717407932286688451184180661896182425146407720200896106972782594074353816976856559136149154192731881799536793952278020111575602690687215217539528844068413212615706148748283390809842096862674624587063162118147296329342208672140579310768036230201215373883446590081758615881700843526985770800598585797556270535676494061384525272633705093700379450870798158524690898899224837771173599552682336201862786298544352857121596238501614264598625434204006735346100065423877754105167377890094610877725403635926873614467000220538879735933336381196360279833046746807584961392423517563397240091080504642554895052672221083262183554720991733960101704922790418086422227869819253341330330303473657141797486765680121594487419506755095088317829112795817007711163602457309929652978072252570265734484349471779062762850021337353035047372876818621690982556931562126676381629408969904796942581683838787984189071986331463608721368059469482360260035180145719485383264535819821225784267241062266585004532012765657255767648125643775784957065188710036095130877008148796013670699216569965576338163461690996450823794690187924132399848802288327159303785930626373652309403761092777864195796835828504305321126956746056544210179882393664780822210690955078763639937146961895981936343726610739865445642581666996976438576258344827789994712700818269746534933681096487799491433660186002942724849843429153435446703677323718457562803787759093162534118125304430752923250872163711604005506202376469648371045839673405028278968588773682673273859003815928294338670252341622762772177779769042024672534035503933589344494042450509248511955926948660420294284941705392384572640971500398084833196305216776490846514970865369990501788417752077933393179508971562968374790286067527621193069249358)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [39022723202800695691659287918774488311152837071326404394684276047230511994890454809526229239299508581907922344828619190786226250690079,20742921001393132898671564694556969956537579460431351095017284930964641889208277203322773728053959323198550768146044741070372,169926008843412544705917457977810697883955851243410463968074141958643892577056477613512453189739334379309067717513360050233650739,557107449792830809639394920713354922351759694221890724000793865483113347094377690633083651297003677364023576755727900407344833,1392048081693556348409373857613979553150341014830413700684770721978280381229221985309520744438569456090756764461288752474756932022100,1392048082354844344533200658003867635887625791745478160381664555350218230057003764920236287706939290200236439982910853510969312784220,559173249695300336511119656050957331851223458856154102811058392968345865191991163588787367579627787629172299293306098402045795,169926008843426090047424554418981809648009785660136528602423459518703866634839255521636028304429560651755411201349230609846873959,169926008843427321360118191746457193368012915148067952723354265650449579974532347054730470480327487623031532915568346672339726250,1419776811216836562155615828294976538651973835058130587592767127345598917839860833762635261943316275056067152376012851144806642069481,20629219020879414596513625338197151675336573528163698113460340323426807109958768522174857349856178044376959394890833688662131625536105203670036479]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 87429985500394472489265250116932923364608271372673373572583344390863273562933812163918631393719813693424572583530765399190965124650818708086253718742795502387695146818792803878693157006888982083843629491752107192215429363956776055306432548143429492465794674252783061847235550917546614205995504133451082934525393683570390853698655665264199844675904969348901160833464763391000028471214108048972700867988087230623287369329668734732596503502244488860759198285048689704671312119280412678689152753601189254957191719567950311264189582033105002750617314937506760905453124754238224704513609507726728433346512218781964791453643047331242076858190476277488952846793686495423054106514932257512960808161396341759501349226695928355594428816224024936821803066048722867479553599219061451427105372537266307065158187891378903086788531797875326628016333714489460629341732526339999122392276666626849887826676640507055862482091239940244831153120786313281636084943546896955943340798748345399378641371950310800933666865361455578958663176296886222266985066692563009300950090554925662918376399801912811163972999810398962181612444438858604891261141621157193986175649468668159707700296369251946065079019052272219633863892540008889982330298472158788978194440828273423990757065665328070244888370334297876008342719588003381312488728866151727349629845972557105007784837315523905988639495816826680238711223991315449970809705578268280681713735363894133833240667979905883106121552361886896837729471805693512630238600361380586893652619584891253392354150325189795487732684699920421885045048050848404091203025978922890780941660740038932969460090630675152372562392288617853679356310607004833337806448931045608380947440532999513343586620158880110105097124454928106876757615971458580429254762057562084966544826613870177088431245249209676097391538519167831860204574671694777539225065534286169957046209939565649437147719172158552380858899745869993733620208644103685686985394588115998313828092813921066242271404317799774515039812742475873828215107459592317098770083946680604389643583488856220177579131219749457284249201309388305665628224128936860462824193272363973832528131929424801256100497440638092064579022680434368830482882529820105926851579498199387719823314203832988215990003602387071290896435124635839170304802355413870432661079847929187515645310600442769617681315966758058198954822624563782847911742457070046655781002354747129095454109252744496024395196360202598559841028306335900577565035919307398835710044335521567434794512560178873291578505428860816880024472878315147627312019231141256349254431941822344310924548099694848608142209053524564567151688939823333813246873048207192292893068298613045919015753785919833686510785299095812155480760799429002947055871358419505980558071799905674319820157842719391574549665032314363273748416635118261624811992787809320027022357945351594784270239369102650644909298876364218522571328049661728284858332998800753168737687240272229381978386306981007721235166640362861458021061682568053979384482817675714712822597650085676673070595985404398115349782912072660719473224184474129985441063112245)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2532094848802872668294868737128536371647653742726448656093265607866529976303938905444198933621058716082821639465196433421]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 14 s16 12288 (Replay.Compact.unpack 14 12288 170968377612088023990110382231707638081000536814486073213721122278472438525246213)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203544637039257124017840266243280740822500787068925379176 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12301
  rw [show get s17 12301 = 3618503004345730155203544637039257124017840266243280740822500787068925379176 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203544637039257124017840266243280740822500787068925379176)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b14 : f 14 = true)
    (b15 : f 15 = false)
    (b16 : f 16 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b33 : f 33 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203544637039257124017840266243280740822500787068925379176 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203544637039257124017840266243280740822500787068925379176 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=29 ∨ z.val=30 ∨ z.val=32 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=66 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b14,b15,b16,b20,b22,b23,b26,b29,b33,b48,b49,b51,b61,b65,b67,b76,b77,b78,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b14 b15 b16 b20 b22 b23 b26 b29 b33 b48 b49 b51 b61 b65 b67 b76 b77 b78 b86 b87 b90 b102 b113 b125
