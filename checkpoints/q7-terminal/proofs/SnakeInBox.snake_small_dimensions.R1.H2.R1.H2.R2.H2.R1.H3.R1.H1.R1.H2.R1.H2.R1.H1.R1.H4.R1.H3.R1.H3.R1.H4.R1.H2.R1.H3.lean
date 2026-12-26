import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 39729766433)))) (.fork (.fork (leaf 4243765) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 85214231748627) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 4506053)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 52615184480)) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 72018749857795)))) (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 121510599237829) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41233498071043) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 4292977) (leaf 105014166282395))) (.fork (.fork (leaf 21441080778755) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 4391265))) (.fork (.fork (leaf 689) (leaf 123709890961569)) (.fork (leaf 113811198713999) (leaf 124806583574659))))) :=
  ⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 131403519221807) (leaf 4588029))) (.fork (.fork (leaf 96211495673895) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 53332555800657)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4473219))))) :=
  ⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 137997098901563)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))) (.fork (.fork (leaf 139105066770555) (leaf 4407763)) (.fork (leaf 124807926014083) (leaf 85222285795459))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 109412615250051))) (.fork (.fork (leaf 52828443) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 85218258280467)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 673) (leaf 69823350956079))) (.fork (.fork (leaf 4571533) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 89618989211651) (leaf 96211495673899))) (.fork (.fork (leaf 4538837) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055)) (.fork (leaf 35737953542185) (leaf 88520954880137))) (.fork (.fork (leaf 53598585) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 67626072629275))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4243787))) (.fork (.fork (leaf 102815008776219) (leaf 4227393)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 105015642808487) (leaf 58384681))) (.fork (.fork (leaf 72020360486915) (leaf 65426915254295)) (.fork (leaf 4489723) (leaf 51809779796))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 110511187370119) (leaf 435992208065)))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 4325659) (leaf 16079800114231795843)) (.fork (leaf 4456857) (leaf 56367819))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 62127843418129) (leaf 476933612333)) (.fork (leaf 15976165094388424707) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 43756789853)) (.fork (leaf 67624059232283) (leaf 53926305))) (.fork (.fork (leaf 25841275035655) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 137996964618299) (leaf 4424185)))) (.fork (.fork (.fork (leaf 58384741) (leaf 139105067229307)) (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 55220799))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 4374815) (leaf 747749031476021552104815771662)) (.fork (leaf 70926889525313) (leaf 85216110829595)))) (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 871577491081897872010833952800)) (.fork (leaf 4424097) (leaf 4440533))) (.fork (.fork (leaf 4587973) (leaf 55614063)) (.fork (leaf 31339772813353) (leaf 53565813))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 88521357598865) (leaf 57465681))) (.fork (.fork (leaf 22541129293831) (leaf 132503030849709)) (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411)))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 56548065))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 1044890912811712427400822308902))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623)))) (.fork (.fork (.fork (leaf 53205321) (leaf 53330676293661)) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))) (.fork (.fork (leaf 62125695672361) (leaf 4210971)) (.fork (leaf 16516610251866202171) (leaf 461496689413))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 124802288099427) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 4489679)) (.fork (leaf 44535388905489) (leaf 58203051)))) (.fork (.fork (.fork (leaf 4391295) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4530727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (.fork (leaf 64328477483107) (leaf 48051224604)) (.fork (leaf 54430859288579) (leaf 137997233119323)))) (.fork (.fork (leaf 4243795) (.fork (leaf 1247920940039705221736103870584) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 95115071037453)) (.fork (leaf 70926889607261) (leaf 50601672770))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718))) (.fork (.fork (leaf 53008689) (leaf 53330676293663)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 4325729))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443643552467) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 127007083520135) (leaf 53823291506)))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 641)) (.fork (leaf 4588017) (leaf 57613155))) (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 53332555767837) (leaf 136904298930329))))) :=
  ⟨⟨⟨(incC true 8 16 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 4456905))) (.fork (.fork (leaf 16228415060087103611) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697)))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 72020360519683) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 4424133) (leaf 52212482138)) (.fork (leaf 95117218521101) (leaf 631))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 18143888236565)))) (.fork (.fork (.fork (leaf 16516663028424859803) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 100617059360903))) (.fork (.fork (leaf 58399683) (leaf 70927023611969)) (.fork (leaf 85214097530891) (leaf 16079734143533146123))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 458543538941) (.fork (leaf 136901614297269) (leaf 53959077))) (.fork (.fork (leaf 4211023) (leaf 1030033819615609698666218127392)) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (.fork (leaf 101716972740661) (leaf 56908557)) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 140204713140347))))) :=
  ⟨⟨⟨(incC true 18 37 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4473315) (leaf 57729259741193)) (.fork (leaf 593) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 458812007165) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 473846227747) (leaf 4424149))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 4243763)) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 56531679))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 54532587)) (.fork (leaf 114912858284177) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 4424165) (leaf 55401045)) (.fork (leaf 4522421) (leaf 615))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 122606352326811) (leaf 35737416605737)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 58186665) (leaf 4301323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358985975) (.fork (leaf 4325759) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 827006209981051255601953816590)) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 54430456635395)) (.fork (leaf 114909770817677) (leaf 54876693)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 58384717) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 55253571) (leaf 35736342749201))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 85216110796811) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 443509318355) (leaf 136905775440087)) (.fork (leaf 58006419) (leaf 107211175518211))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 114912455172233) (leaf 4530727)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 40134925950983)) (.fork (leaf 53332555767885) (leaf 136904298930377))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4325661)) (.fork (leaf 16480616639220310139) (leaf 4292939))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4260161) (leaf 4276521)) (.fork (leaf 58384685) (leaf 72022507970563)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 4358525) (leaf 51944013910))) (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 822024830477183337389646970892) (leaf 16228362279233740827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 461765157637) (leaf 140200686117039))) (.fork (.fork (leaf 124802288115811) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 67624193450011) (leaf 53942691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 134705544077493) (leaf 99513654485013))) (.fork (.fork (leaf 4596271) (leaf 52231030431771)) (.fork (leaf 4571547) (leaf 56892171)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 841863303177095435342177665044))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 802244386511814691661852196868)) (.fork (leaf 4555235) (leaf 452368769771)))) (.fork (.fork (.fork (leaf 599) (leaf 911196409186092209084383756336)) (.fork (leaf 53332287332425) (leaf 4210991))) (.fork (.fork (leaf 70926889394241) (leaf 85218258313243)) (.fork (leaf 4587975) (leaf 67627280851043))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 69823350956087) (leaf 4505997)) (.fork (leaf 54122937) (leaf 53331750412365)))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 473980461859)) (.fork (leaf 74225826193411) (leaf 57731273269289))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 4456945))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 470758843163) (leaf 40133315338247))) (.fork (.fork (leaf 136903762026697) (leaf 89620063739907)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 87421577486363) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 132505178595473) (leaf 4301323))) (.fork (.fork (leaf 58384669) (leaf 72018749874179)) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 41877512257)) (.fork (leaf 110510650499207) (leaf 435857973953))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809)) (.fork (leaf 35737416605713) (leaf 4260225)))) (.fork (.fork (.fork (leaf 4243739) (leaf 16512106102483017787)) (.fork (leaf 812149115899509319876720771140) (leaf 123709622067353))) (.fork (.fork (leaf 56351433) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 476799378221))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 7 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15976151900248694787) (.fork (leaf 136904835915977) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 440690401997) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 40134926016521) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 4489627))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48185458718) (.fork (leaf 54431396159491) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 68727732084845) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 4424117)) (.fork (leaf 69825498701855) (leaf 4227441))))) :=
  ⟨⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 467805692693) (leaf 8246941245443))) (.fork (.fork (leaf 141304358969537) (leaf 26941189365777)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)))) (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 460288582399) (leaf 4342113))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4235779) (leaf 57731139051561))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 68725987057741) (leaf 4555265)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 4358465))))) :=
  ⟨⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))) (.fork (.fork (leaf 4506023) (leaf 72022508003331)) (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 42414448713)) (.fork (leaf 53401953) (leaf 4243789))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)) (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80823165411331) (.fork (leaf 18143888236557) (leaf 16512158879041675419))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 4227345) (leaf 124802288148579)))) (.fork (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (.fork (leaf 85216110813211) (leaf 16084264681195659291)) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 466194883345)))) (.fork (.fork (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)) (.fork (leaf 451160662759) (leaf 95110776053773))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 70925010083873))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 62129856700463)))) (.fork (.fork (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706)) (.fork (leaf 4342033) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 58384657)) (.fork (leaf 72020360470531) (leaf 138004481400955))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 24740957921293)) (.fork (leaf 4555189) (leaf 41743278143)))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 53328528777233) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 26941055115281) (leaf 950815326183454880137596502112))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120406925860891) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190)) (.fork (leaf 4456855) (leaf 55810695))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 139104933028021))) (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 4407707) (.fork (leaf 133606166782051) (leaf 54893079))) (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))))) :=
  ⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))) (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 69825498701903)))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (.fork (leaf 141304358969585) (leaf 26941189365801)) (.fork (leaf 136905775325399) (leaf 70926084087873))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 48933703852041))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 54155709)))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 136905775440055)) (.fork (leaf 4465183) (leaf 96210421899279))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 123708011454623) (leaf 132504104607917)) (.fork (leaf 123709622395033) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 4309289))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 72019286777859) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 53385567)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 53332555735117)) (.fork (leaf 141303419314385) (leaf 141303956250849))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 4522393) (leaf 124801482776643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 70927023743041))) (.fork (.fork (leaf 85214097530899) (leaf 16084238292916330507)) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 67623924949019)) (.fork (leaf 441898509007) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 708149458509379421723259224078) (leaf 70926084202577))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 53332690001999) (leaf 40266702889))))) :=
  ⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 109411541508227) (leaf 52642485))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 85216110796819) (leaf 56154801)))) (.fork (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 443375084243) (leaf 140204444672215))) (.fork (.fork (leaf 57990033) (leaf 76424849481731)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 119311307448473) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4243741) (leaf 87421577420827)) (.fork (leaf 127008827564131) (leaf 4227369))) (.fork (.fork (leaf 70926084087889) (leaf 72019286745091)) (.fork (leaf 4555237) (leaf 454113813233))))) :=
  ⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 625) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 62126769446957)) (.fork (leaf 16084304263614980227) (leaf 53332287299657)))) (.fork (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (.fork (leaf 140204578889967) (leaf 15971647750865510403)) (.fork (leaf 457335431929) (leaf 4571575))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 123708011454617))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)) (.fork (leaf 72018481422339) (leaf 138005018534011))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 65427854876743) (leaf 4243781))) (.fork (.fork (leaf 4440501) (leaf 4260209)) (.fork (leaf 88521357615247) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263))) (.fork (.fork (leaf 443777786579) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 53332555702301) (leaf 99509896421429)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 4506057)) (.fork (leaf 140203907735783) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 29139004465157)) (.fork (leaf 4571583) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 132506252353737) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 58384705)))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 118207768879239))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 57432909) (leaf 4276569))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (.fork (leaf 4260113) (leaf 1105924)) (.fork (leaf 54499815) (leaf 4555255))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 458677773053))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 44535120011273)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 56924943) (leaf 4489665))) (.fork (.fork (leaf 4407779) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 39729766433)))) (.fork (.fork (leaf 4243765) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 85214231748627) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 4506053)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 52615184480)) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 72018749857795)))) (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 121510599237829) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41233498071043) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 4292977) (leaf 105014166282395))) (.fork (.fork (leaf 21441080778755) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 4391265))) (.fork (.fork (leaf 689) (leaf 123709890961569)) (.fork (leaf 113811198713999) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 131403519221807) (leaf 4588029))) (.fork (.fork (leaf 96211495673895) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 53332555800657)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4473219))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 137997098901563)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))) (.fork (.fork (leaf 139105066770555) (leaf 4407763)) (.fork (leaf 124807926014083) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 109412615250051))) (.fork (.fork (leaf 52828443) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 85218258280467)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 673) (leaf 69823350956079))) (.fork (.fork (leaf 4571533) (leaf 54139323)) (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 89618989211651) (leaf 96211495673899))) (.fork (.fork (leaf 4538837) (leaf 1005271996146404660473263865878)) (.fork (leaf 455724622579) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055)) (.fork (leaf 35737953542185) (leaf 88520954880137))) (.fork (.fork (leaf 53598585) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4243787))) (.fork (.fork (leaf 102815008776219) (leaf 4227393)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 105015642808487) (leaf 58384681))) (.fork (.fork (leaf 72020360486915) (leaf 65426915254295)) (.fork (leaf 4489723) (leaf 51809779796))))) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 110511187370119) (leaf 435992208065)))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 4325659) (leaf 16079800114231795843)) (.fork (leaf 4456857) (leaf 56367819)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 62127843418129) (leaf 476933612333)) (.fork (leaf 15976165094388424707) (leaf 106115288719541)))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 43756789853)) (.fork (leaf 67624059232283) (leaf 53926305))) (.fork (.fork (leaf 25841275035655) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 137996964618299) (leaf 4424185)))) (.fork (.fork (.fork (leaf 58384741) (leaf 139105067229307)) (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 55220799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 4374815) (leaf 747749031476021552104815771662)) (.fork (leaf 70926889525313) (leaf 85216110829595)))) (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 871577491081897872010833952800)) (.fork (leaf 4424097) (leaf 4440533))) (.fork (.fork (leaf 4587973) (leaf 55614063)) (.fork (leaf 31339772813353) (leaf 53565813))))) (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 88521357598865) (leaf 57465681))) (.fork (.fork (leaf 22541129293831) (leaf 132503030849709)) (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411)))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 56548065))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54663675)) (.fork (leaf 732911281978543932467369525284) (leaf 1044890912811712427400822308902)))))) (.fork (.fork (.fork (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623)))) (.fork (.fork (.fork (leaf 53205321) (leaf 53330676293661)) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))) (.fork (.fork (leaf 62125695672361) (leaf 4210971)) (.fork (leaf 16516610251866202171) (leaf 461496689413))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 124802288099427) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 4489679)) (.fork (leaf 44535388905489) (leaf 58203051)))) (.fork (.fork (.fork (leaf 4391295) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 55528894341157))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4530727))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 99515801968661))) (.fork (.fork (leaf 64328477483107) (leaf 48051224604)) (.fork (leaf 54430859288579) (leaf 137997233119323)))) (.fork (.fork (leaf 4243795) (.fork (leaf 1247920940039705221736103870584) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 95115071037453)) (.fork (leaf 70926889607261) (leaf 50601672770))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718))) (.fork (.fork (leaf 53008689) (leaf 53330676293663)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 443643552467) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 127007083520135) (leaf 53823291506)))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 641)) (.fork (leaf 4588017) (leaf 57613155))) (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 53332555767837) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4374813) (leaf 4456905))) (.fork (.fork (leaf 16228415060087103611) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697)))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 72020360519683) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 4424133) (leaf 52212482138)) (.fork (leaf 95117218521101) (leaf 631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 18143888236565)))) (.fork (.fork (.fork (leaf 16516663028424859803) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 100617059360903))) (.fork (.fork (leaf 58399683) (leaf 70927023611969)) (.fork (leaf 85214097530891) (leaf 16079734143533146123))))) (.fork (.fork (.fork (leaf 458543538941) (.fork (leaf 136901614297269) (leaf 53959077))) (.fork (.fork (leaf 4211023) (leaf 1030033819615609698666218127392)) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (.fork (leaf 101716972740661) (leaf 56908557)) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 140204713140347)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4473315) (leaf 57729259741193)) (.fork (leaf 593) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 4432411) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (.fork (leaf 458812007165) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 473846227747) (leaf 4424149))) (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 4243763)) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 56531679))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 54532587)) (.fork (leaf 114912858284177) (leaf 72019286728707)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 4424165) (leaf 55401045)) (.fork (leaf 4522421) (leaf 615))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 122606352326811) (leaf 35737416605737)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 58186665) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 141304358985975) (.fork (leaf 4325759) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 827006209981051255601953816590)) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))))) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 54430456635395)) (.fork (leaf 114909770817677) (leaf 54876693)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 58384717) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 55253571) (leaf 35736342749201))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 85216110796811) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 443509318355) (leaf 136905775440087)) (.fork (leaf 58006419) (leaf 107211175518211))))) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 114912455172233) (leaf 4530727)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 40134925950983)) (.fork (leaf 53332555767885) (leaf 136904298930377))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4325661)) (.fork (leaf 16480616639220310139) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4260161) (leaf 4276521)) (.fork (leaf 58384685) (leaf 72022507970563)))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 4358525) (leaf 51944013910))) (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 822024830477183337389646970892) (leaf 16228362279233740827))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 461765157637) (leaf 140200686117039))) (.fork (.fork (leaf 124802288115811) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 653)) (.fork (leaf 67624193450011) (leaf 53942691)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 134705544077493) (leaf 99513654485013))) (.fork (.fork (leaf 4596271) (leaf 52231030431771)) (.fork (leaf 4571547) (leaf 56892171)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 4456953) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 802244386511814691661852196868)) (.fork (leaf 4555235) (leaf 452368769771)))) (.fork (.fork (.fork (leaf 599) (leaf 911196409186092209084383756336)) (.fork (leaf 53332287332425) (leaf 4210991))) (.fork (.fork (leaf 70926889394241) (leaf 85218258313243)) (.fork (leaf 4587975) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 69823350956087) (leaf 4505997)) (.fork (leaf 54122937) (leaf 53331750412365)))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 473980461859)) (.fork (leaf 74225826193411) (leaf 57731273269289))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 4456945))))) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 470758843163) (leaf 40133315338247))) (.fork (.fork (leaf 136903762026697) (leaf 89620063739907)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 16476099295160590435)) (.fork (leaf 87421577486363) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 46440415236)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 132505178595473) (leaf 4301323))) (.fork (.fork (leaf 58384669) (leaf 72018749874179)) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 41877512257)) (.fork (leaf 110510650499207) (leaf 435857973953))))) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809)) (.fork (leaf 35737416605713) (leaf 4260225)))) (.fork (.fork (.fork (leaf 4243739) (leaf 16512106102483017787)) (.fork (leaf 812149115899509319876720771140) (leaf 123709622067353))) (.fork (.fork (leaf 56351433) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 476799378221)))))) (.fork (.fork (.fork (.fork (leaf 15976151900248694787) (.fork (leaf 136904835915977) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 440690401997) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 40134926016521) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 4489627))))) (.fork (.fork (.fork (leaf 48185458718) (.fork (leaf 54431396159491) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 137997233119291)) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 68727732084845) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 4424117)) (.fork (leaf 69825498701855) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 467805692693) (leaf 8246941245443))) (.fork (.fork (leaf 141304358969537) (leaf 26941189365777)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)))) (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 460288582399) (leaf 4342113))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4235779) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 68725987057741) (leaf 4555265)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))) (.fork (.fork (leaf 4506023) (leaf 72022508003331)) (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 42414448713)) (.fork (leaf 53401953) (leaf 4243789))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)) (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 80823165411331) (.fork (leaf 18143888236557) (leaf 16512158879041675419))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 4227345) (leaf 124802288148579)))) (.fork (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (.fork (leaf 85216110813211) (leaf 16084264681195659291)) (.fork (leaf 136904835899593) (leaf 55990941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 466194883345)))) (.fork (.fork (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)) (.fork (leaf 451160662759) (leaf 95110776053773))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 70925010083873))))) (.fork (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 62129856700463)))) (.fork (.fork (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706)) (.fork (leaf 4342033) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 58384657)) (.fork (leaf 72020360470531) (leaf 138004481400955)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 24740957921293)) (.fork (leaf 4555189) (leaf 41743278143)))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 53328528777233) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 26941055115281) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (leaf 120406925860891) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190)) (.fork (leaf 4456855) (leaf 55810695))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 139104933028021))) (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 4407707) (.fork (leaf 133606166782051) (leaf 54893079))) (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))))) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))) (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 69825498701903)))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (.fork (leaf 141304358969585) (leaf 26941189365801)) (.fork (leaf 136905775325399) (leaf 70926084087873)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 48933703852041))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 54155709)))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 136905775440055)) (.fork (leaf 4465183) (leaf 96210421899279))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691))))) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 123708011454623) (leaf 132504104607917)) (.fork (leaf 123709622395033) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 72019286777859) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 53385567)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 53332555735117)) (.fork (leaf 141303419314385) (leaf 141303956250849))) (.fork (.fork (leaf 16223858129850556443) (leaf 138004750229731)) (.fork (leaf 4522393) (leaf 124801482776643))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 70927023743041))) (.fork (.fork (leaf 85214097530899) (leaf 16084238292916330507)) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 67623924949019)) (.fork (leaf 441898509007) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 708149458509379421723259224078) (leaf 70926084202577)))))) (.fork (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 4473337) (leaf 58384753)))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 53332690001999) (leaf 40266702889))))) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 109411541508227) (leaf 52642485))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 85216110796819) (leaf 56154801)))) (.fork (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 443375084243) (leaf 140204444672215))) (.fork (.fork (leaf 57990033) (leaf 76424849481731)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))) (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 119311307448473) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4243741) (leaf 87421577420827)) (.fork (leaf 127008827564131) (leaf 4227369))) (.fork (.fork (leaf 70926084087889) (leaf 72019286745091)) (.fork (leaf 4555237) (leaf 454113813233))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 625) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 62126769446957)) (.fork (leaf 16084304263614980227) (leaf 53332287299657)))) (.fork (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (.fork (leaf 140204578889967) (leaf 15971647750865510403)) (.fork (leaf 457335431929) (leaf 4571575)))))) (.fork (.fork (.fork (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 123708011454617))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)) (.fork (leaf 72018481422339) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 65427854876743) (leaf 4243781))) (.fork (.fork (leaf 4440501) (leaf 4260209)) (.fork (leaf 88521357615247) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263))) (.fork (.fork (leaf 443777786579) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 53332555702301) (leaf 99509896421429)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 4506057)) (.fork (leaf 140203907735783) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 29139004465157)) (.fork (leaf 4571583) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 132506252353737) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 58384705)))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 118207768879239))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 57432909) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (.fork (leaf 4260113) (leaf 1105924)) (.fork (leaf 54499815) (leaf 4555255))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 458677773053))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 44535120011273)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 56924943) (leaf 4489665))) (.fork (.fork (leaf 4407779) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,15575365796859970,127596536662731886695,955101107435453978611821,958347734392426859696238,1611688953327247546187051329411645689663608,14383355602767993,127596536630518583425,116292382422731106390146,8451416384296620163979120773,8448998237527640862274719879,8448998237509485726276882568,2520761214370643857659362973193361171407852240965789,8451416384296690532723298463,559878120757257931113495510918467775,534221862874826964826637699710554311,126803903128046244049,8212023098997335974059544794,8151540208397254207411687643,8313575523995877288760840421,3822993396831870252159535780070,3922040688347417082706274947303,4476666848432160529054060122344,4476647504438383016675815592169,36775956714,38923702507,40534511852,43219194093,44830003438,45366939887,49125495024,51273240817,51810177266,52884050163,53420986612,53957923061,54494859510,55568732407,56105668856,56642605305,57179541754,58253414651,59327287548,60401160445,62548906238,64696652031,66307461376,68992143617,170744811778,968393193505261845844227,971639856491031745892612,1895449268485,1901354979590,1907260625159,8451390126077147916300030235,127989809984170758429,70363060031578063471875343061287,15624128417435959,15575371702440248,1038482444534174224814395,8507328170868614942659023190,8451416384314775299976958305,567325449876820817689173205617578371,303476245283290184458277256,955101557795416715661705,535943936503463602277570936607707536,14334971185566097,35977850630873488849076213317991452792426907,1761687081372,65232436786385990002377797505441,125911208355,148996395428,145238757797,133428187559,955102134256169019085224,54766539178,121467850038112489899,534159391468684467396445190305714606,118260847290719539632,121467608145554379190,117432083801528930757,36707420013073708974514398740386728678363606,4377205961605675264886958593551009681883,35857698389020874101051763016595829231292892,121503834853592469982,298430265989197074789641270440882180580,244597424051107799771622916636940866034,38306769786975262548694898094402402343784959]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 11520695120251240870257661060476738551463798452031090749996704099814092135538114090174420002448473219806938300984743072483664466848485062174376577859751866159616825262974704446399690174276365246453789028709450418020325040132229827748634360342524931099367907649037738102794174211912570105271137589602140107214407366234574215361712056598480261688399821286898976918171690618519229342508375904704378448642668582469489631798687410609159447555790106636411312689214440836116491615230335665237731309860290325442091390674761549890489899216786974403035258609102373057839986956364992185038268216185708954842506944952262830084531023609305636138022469098077281819767614177467517597637382244869743911235642232303480727110755069595961814700081088064640382370799892824385930789392963281265342571496124525321921219975075890861072037564656136216312125533641982913505322659983707078443888864401678875423864520668866040459119958411489345420883286928163467874947323333275946732232950421905169527933768072047932299553059675011486400934556544263664808138316651393596172000928086582149816186066366181671737608932771830811733473183759929909481019586222696780464711080738873092126264210442073711853255504547768528381205084520926561780853024773025528376397525650958349733926915791607330551956848703381166002711930625260069824526160003358292914656584547581834349410308086135644754532345839776103559055977826947223790076567256972338972544071397301503782682820867822559654972236109959033340842609978820991251145217263514928644157231340390702807629028287789246422333948418056732069336672494341794047304577454752194989556667168290564488669419968188739108775008521258201604194888143130136761186798225897984359285190787026199100294125178110327954868787847710692386157335782817565335795917075632807739016193034982486799850130311252865469066770663408215240225142337513657474738806009462639769789041291301955789045506020738646444200188581382152293158608679183059339859777190880178066032271575376755470169119699349117755771367139247933101120047251956043196928024252823869721635095799400940442395910493705378421723878537720957364337532600893886898980279140928836973874729650379655976856028904304967838526445666531589934006273186291558517111619642673896843972285119985368550860900946132740111626451444176539552272503290109798790755754488856969791682008591046467321229396091327928600659201359031677402531054439485019442778854846858965743190351475161473466688074722845364421906623759546463674592314645809034701807209237346580955499195668717248188246035556385837914574227105251102573810567168409956037854494113356060640699642343464432282141932651226993601829537134529397254930111502419954837357882098900824731793833069462468538781636600829091204554502326730055212723433832275367230145134814739990283568863566214345008922158719418726257738848248468842315006647647881325745152300586878814341174928531604039291793651495369552697461210171819459790603202419955206598763769597683810848824311079462196764479694854337946033420844763522371445749135203408633924106587190537085287165917713386922161934424449053785999455605757727340084706944830341303346685189246067709402935599184189459398)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [252573684006177816238196290913606439430,546983182625080778814998620563149330,8153984033592630577723019797,567244319581955947308330195986780721,148461097593,142019304843006672461792307577613645725559239276099615982719649,1840079803042,3644632100508856551023087981227,15324652449206959,1797660381874,15320253865824948,1798198039232,311057201673539447808240220712296157895,150605697736,126769088193474859722,1846523040460,121503641340619854543,1834710438608,15223485031092956,14682447462109919,337644682622688423273093138116352283360,121467801659600868065,15421421283807971,148459786985,123125328636371276522,15131114779874027,119089606531404501742,126764729727234609903,38682501290526603175637321275183071092642549,4721985020816235739213540194724495856377,32129357318943664109058115315831546,3268289863133344097525284803323,70581075010332554258768285504255,1051739546661867618931459,567179788214572678761046820105851659,147386045196,309730488805481682230601140518833459982,123954087878666982161,15025548778312466,14928779943711541,122296565148254540598,127161046494980150072,1051739115552189626389305,8398524109233535368553403194,8345329897430965788102202171,126372767029025149756,8371927150906203168004215613,546821161032739108244619823184712510,38682441475266792854423040603865357403099976,1051738754028333201691480,128386126751916299099,8451413137669663191098037086,45110495644783211040979675639321439,1041729071504341245629284,121503834854666343270,126764681347112178535,123918058929422537577,4971874301383395579727426818922,124314230557874656107,8451413137669733559842214764,121936281575574475629,150607008622,127161042247548441455,3367337155829698736964179202928,68800059097207241285037682955122,69235813985132034476676201386876,8533844405090736984523903872,1870148244353,41945271053836209382297112546186115,15122317612913540,69235813985132070505473220350854,70581075010332608579074835452810,225985960004830868458990729612585735054,15623750214062993,14981562944295833,69235813991036703948119510979486,4736615763168766612058005986942802564001,4692738435204877347167925724912848835490,65443336313468968690506807743396,135576196005,69235815202176403069772645077927,69235818830280045900932190639018,549169008486529847832570688017601461,147387618230,14590089022247863,43893531317140859200334999466349497,303082401606292808860307489078749959099,15623756119839676,121900248380509000637,4736713942984869075854294350433337349054,244597423456874819511909412645270721471,334986226591506927531424716490396046273,46710264770,14827588903343060,127596536656289436633,4377674729290290404002019519846198383585,546815377376875566947975494476338147,127596536630517535720,38050785728366271037101402263578884733768691,546977626750184466028324873293632501,1822360900598,1038482426519775446143993,244597423575720690355786573903255999483,69216006944503450358085948642303]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 54325310883078368498590265619252665166178095112953897327218103025331005856778699416549931319821097390538121707943348673571569247367638245492998788044304649539166395921435661822423839772190598945220906637666710878702335647248028625954150339640259813461487050316660276330516454726587551296016754375390754421262293908673359963889281926534890702196168359684735992530576276729659622273521879686554116921774081823484061905887888896399465577767008131427571430345620617037449995206626894485549799417152242477489200882990267734288351254882417140923087690751483623567302597242054450684516765100776242767187039731839123138204523954045460997202591568295499807371000250084887792044260641529892632968281404312818648244816824386774254106787504906618444869965084982502558997407118801656389954713354739150749375906367049476363341048911343580550824565608705594028112539692020972627431933098470015490044883502660551144848533177329027791906180458324341781873342395800086644321940724703428718092532935944419014825457767340238118099944079083085937216612898861168359329466930916936433193395768981199949120739719095589114308661197255644380294364960365401702291763561295312955072503221484648705518172684798344741367175008871845902264861454869219288296605745170774460880558630975326014284882453563371547884158209656351760217376000545291755974324663417174650816568077936603744044948882506241030800584148155486262638684598768575133672607158522626661805067071705735378411006584685881104189770550606828387120741881061535620728642018353541253887369381659720636667300138730234782268762525994313084933947533010503675211233322586904643608576930826543234003303500247880361380430077732916849320222639410566406637191022958111614237186977165191897479525539036439301037992866440846712959082719131514371069804929254396305072816894493635366245868129155915728837820485892560107660817376566624508411686602860122841540553365041154071942633205006868046799712588114821357305189015976025494014841068957475260107814571431071841439852750235380598200056793659121261700228085297702467556818002596168353288608740646098883264277308782610337129218271766033559683368817721687536987013570721727833523260665361767875288507730034567051318049388498173896396217861664260033555278364765280931506173240225829665740775981839476054344346414462434484070621165787781762632002566031103854831132360845034761374500076807420511909041359506965739353076607499439902751022381085851530948903964056562920618766670261832799812364741346051087608148923579386323288072150669034553616506699579059006040834154561766201680981791216798115877875881944640768915138585030101332384818865106762010025777785067693997489897628881951738380696487440783169293129504245543760277954644952701148173244662080315015308725881837273761768085718978355248197264039749548403532667278442698795997322914231689396762084975757205248771939345653423288273311203448431873630903139190965589261551091167903788382691411917299592712358748902330827175225628563267747760962893636982493057755758727384196906945569226701176838985809755391787030802274133698717739176086729466800827473588541219819689809667696286916889154870254219340693772602333299167555585895921358013226924718032642056932688804920211345142766857033261565506368361638437607370859568224751192637)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36997412994932236559293698757727245,1798197318670,122296560900822832143,576495316749756603471949587488773155,37484250259842012524943799266415677,1845984662591,1038482372476579113145408,1845986104386,1857798706243,140938351687,889037297704418389391958189887704391847960917907412049,42269611266746657269405941041075283,244597423456874819511891398246761239638,1031694024579704590013529,36843219267795362675362925625846749343093865,244597423595527730689330853911855600746,536106819703285084814494500604974190,7932994252207748413214790770,3803107770711970567280909096051,8451637450077511537241461879,14836409692427384,961890536075294134080644,173062407803845322957467806200795252531685619244535633777839,546977953566354837368717446662427829,64551332811331583524060514063548,550709530694923200685221908374983875,128386078372599272650,550709530694924381276842625786287316,8156659550091542019687159023,67205477468028906842855003231474,67641232361857360699619494958324,67859109808771587628001740821749,68294864702600041484766232548599,20179945110989845715232961173714693960847376169662780667,15276268031677694,20655856812156839289001045978723841433014066630753359106,20254773994820844939352572342711846451363849751119369476,66749915533571886901692125517071,8345251977951424170941322519,8318655609919902329097786648,8292059241888380487254250777,8265462873856858645410714906,8238866505825336803567179035,14735224557114654,4575714142308998702820921644320,5358039045545741793034449818914,123161357585078850851,559878120757249813249022404493907243,20317630257239515417351093914435229551563122262671463738,4338039321449963725856814863675,4337971620718603565688125330748,65462505040969630341123549533505,274454940333379726998607176,123918058931033347405,4912455596463784758257938601294,303472702211391326654403923,303467979844908465599124824,69235813991036703948121926899033,8451637449356935600889206106,38682441475266792854423040459743572257477979,29857420400348812579478538015905116,27585869709377320450984302746441055,37970849813664483375029323816408417,36997363477330665144080504037938530,24015403004543931401038843736167779,25962752096817538778953089885312357,38620193939783666787487944146785639,25962742118342495460176383590798696,4912437462133768681051288769897,321692972949234104031969997296585807210,190092179422203101527254319251832903020,2693854246634682870958395889005,236621000826574076888484617188686304622,3644650234838908665829292250479,3248480404358026903089244673392,3486193907448908483640414967153,3486193907448872446047302980978,3644650234838872628229737813363,3644650234838908665822849799540,3307908780684086572791647114613,3486193907448908483642562450806,3486156430305742534773857850743,3486193907448908474844321944952,4120135278462438794664872514937,4516285765982939033117445461370,4516285765982939033117443495291,4516266421989107470946063881596,4516285765982939033116906624381,4516285765982812925730270483838,4635142517454610866996138087807,4635142516864261006841076127104,4338039321449963725856814339457,3406956072347351475513652417922,4575694797429831507103957063043,4753999269073820613670764811652,5070913132336882697304813868421,4912455596463820795857493038470,4912455596463820787054957565319,4912455596463820795857494087048,203386325649000752713786837833012024713,3367337155829644687171580990858,27585315112239720600590357585597835,29856945013239396743135804331038092,28558900489821458297975682028311949,8451637450077511537240413585,1762224018834,1774036620691,1810011362708,1810548299157,1834173502870,1881960846743,1894310385048,5486784809631421341623958738329,44785719597174923942692205560665498,44461201043516497215909049540089243,44947978874004137306083783570953628,44785977091124784314196519618745757,43812421430149504133847051557016990,44786076203709068153779755927016863,44461557650050641426996599906440608,42837340469862738669863241236420001,4736716620114328340358944851130610750882,342953480047288922475410613373931754915,352258076017783333585737262795894166948,350928848021998417712833455735613822373,578212002633638396551788109022762406,38803245693227757678421519636638503999542695,2918428407213271075427887035313955492238760,350936555694264008684753275828303762857,356253467677403672176368504069425141162,146312172971,146312959404,5397653126802873961831221794222,44218069622222537542325996582737328,44218049870799285927118155486926258,528804429274476887153904025895802293,7883151592712914041070687672,139865527737,139865724346,139865789883,139865986492,139866052029,346276550036751212157670131024632616383,2836760639152245844196677129530331121489345,42269433000960491897992718200411587,42269690494910352269497032258491845,42269789607494636109080268566762951,138791065032,138792113609,145238889930,43893293574614250444038526504080844,43893650181148394655126076870432206,150606681551,150606943696,5556109451831402637018309694930,45515886342906384077954306606962132,142549751253,2891205817859595998350817066719414035322327,144159577560,144160363993,356910374003030539140900587506875373019,5437267208060006130627993769437,44542568424457712653901311507502559,148458673632,148458935777,148459656674,5476881289317138299424765744612,44867086978116139380684467528078822,148998165991,148998231528,148998493673,45029366006368604359283886634178026,45029346254945352744076045538366956,140939728365,140939924974,142012093935,142014453232,42918648374063510722972253082228210,547221897164575450549104420306556403,125539552712201344501,126332283006326478326,69235813992955435547764557420025,4540659061074092115039423811630672221691,4540659385592645773466222652380730725885,123125328637445150207]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10454544481032398671658142393470866332033352510007856005301068705047196739692111843590275922643439392600328926664927199603001411451447799128839442189234036020807570682408071840894607542772359114931889168207494149018399504819609432841781873709244616409350215024316569041234934954440239515281579115552687093660275346602093998780487324223499698319420519609097354736243717672121353708409187198259296566301763733668586526930323062080118150840605041641865842264780216670765047189210173626407361866388063616480162274799576897982602996530911550307341407165982245457395296881609067509062251976563672382152743562268867712695906864625063817342860906036277836902751631945810676973240224946052235112580431779026498356709085218376648830334289649176374838686987724842749200811388991104913897409510345251484640820830325823036698657150002132060748097020328010629332329138370617183292054701757425945221188626526376185421314319381719032977144173639209787204516148940208104510203449291671240697874995545852234594080332972020297860642248647356911075561409757360961399334177080430957800053855424493894715588101266561116002556676583591252975287773044783814757070557340682123493241831916705795685863224581577770956167918511217649341271342798354133750136326456921529294530572644130256385657023585833669649682434386575199476694803639443051929084158062439242448635509767645784493007662313668073558058288105161043477954095554901421286746173976601659102500145713204088063379791768016185762327158026655501326603721559294671401468485192278998390396042120254377913519083003065964624897040193510092235772866611202239458054650541770474542863293959875869082468890974259134797734520776512803721536911640118291317015499649105262011073476127708856138998251423420820849699520444462839445752128674882579298042011954904004057473146610090166375144572635400105158034352824126316143795764398855765872620089930475741123209018786708020535183608988843073227638780318871564628804691135395371809159216704976145399574550464427517914313734917206867350603817096009982271992446897051135416591658105379969163767478014642857909073817138541801348272634585938021839137392373924715928581211837940641450507819455555808415729745327461210724567858036849169367292174100249874997727296882046481716470620562652498604676020573777762337203033016493248937979836762801942845892286001779962370258230524938772560357910373267766699383450972245661351278847050320946234948205742117666103053599782345720556436518489689145945710717603234642912497087247832630835857868352638690397001566846281523808176996752751433777893256797639210556240702108864969054907053353044073447427724488219873481515056240631473348489831920573524469236793195207036946658703383861623526301918270902424518652653461507985280948878415680407168973811710539022057103718661518479562679447036106322689677955201960394027628836188690755840681418742784228480314856884739232324856606379821866367187371138167787920119931369145735348411934000524758108748241378017426747790521954853841875762182056536024802099463694730416656022484805495154202719674717167477191126306120569780278609719666877282488042707689349393867395891007888767911892244271097932690209427445795943113292749248381949077920676074974401863468597949481185223114959990643529737062067229111822048235537734474390039945067375574323473943344484427300740872207576837063589714925031780981365053229251687401624672635144441092991997689583173770356341053407144685727227026719491649926706708920162896262905446049552923898954013872211170601577009822298513724157866765882767531210808843699605492383378049225879372024895259076844647355408658862490224654541513942057339185737765752156)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36962998660951939142250800645802330245305858,558093268712135992523297119877666308,127989809983096886789,8615846824533484254498002438,118693294010553800199,119053577582696928777,123125280256248845835,302755973179337207716628131762640553980991739406,36843219267795729181776880734129774940722706,36843219267795768795858137866298572786439702,4569902563759190751883505828081927558680,554523564621892117937061686239761946,554523564621893003380777224298436124,37202557447264359055945085551459665806038561,124710789224084608548,125539504332078913062,4586521565243464228630873813984763254313,125539552713275217451,4601143073207005451210001295472451393070,4586521565253371375722615702271308928561,127125013299914675766,127989761602974455351,118296880485785015867,119053577583770801725,119089610778836276799,120710959421247788608,536106255205041478798066194369844801,7991968198422224904444122691,36472992052585609469737219363277668569781833,3049092192575986951805936803254530428999243,2940201835161286643497656928876364601333325,2967424424514961720574726897470906058249808,3010980567480841843898038847222172389316179,3021869603222311874728866834659988972082774,4476666850645913948481252333144,4476665639506340921022762554970,362231181011123784804736582377740342877,372865004977403111787967038859983099488,367548092994263448296351810618861721187,27422946905149826026989548906583654,36186334530543126292342419812619880,36348613544294975410179333151954538,34238985495088146722386423364818540,25962128096456232452716146101065326,25962752021863695240988312292726384,25962752021863695186934120842270322,25962752021862809743218582783792756,25962752021863695240988311486994038,26773998937976510772478590708946551,26286993318060046824709804441835129,1611646414137130074417645222943598145803899,36835133924361464179372770690438781,40729594281769217737377141439010430,32940752769725387986456499514873472,3049100169323353699370675084865398802060930,2967432401262328468139465179081774431311495,2836714115766636157919455234969257122535050,212681753306747125441132805437084669583,4393111670615706698093539061529038657179,7991961705168306560635377311,4393114347893774380114035022566208411296,220668399459952862018772237913366632098,413067244751843924883012534374472084789309273351767702607149242033,2447661063330048512720323292452462393105862191322803,2407469768303428076839559611747699690166747995936442,64551319513147405644548123236031,69909253375505328485190044751555,8533844406189608695457748677,8262774666142148477591557831,1372732979489838561753314787516520535555443749035060507623659222,576495772311708179106422151288788695,69691375927705657841269740213976,300793513042396699627833660039170524246769243865,2480469027766967314089891468659669113226186436220638,536106195780292816667783229658470123,1051738321682768973371124,8478009210553279853588748026,567164715056655078543100153860986621,961889959614541830657790,8151553195445514046972729088,4601143073197098295116248308012542859013,8615847119681389467405227784,68344497162750221343874805241611,38803229740869007490613434010052008860882700,23684758059905810418489893410295223799673427725,7965372125988961606546855694,20712726763868659383354187762934497438433364631659583250,565232676908339335781865885956937518,36711272118320581806446543124420628863620918,7965365632212632336587396922,250681390148451862186291525655141008399938740583395044556876502662182123741921366663501640,35977481770104668449321094406041303607514955,1051739150345117590460237,7965365337064727123680171854,8534839054684247048303482706,65252272841234244674155075639124,1051739150345100408493910,93547211899800234557523847853071971112790748043096,536331471165347983835383558224058202,547040583436076065819227706903074652,28558900526089675608296515823441757,1017796322570415821774348220733730021187127873902843742,8533626586927744031986620255,572681550304903623136531133438465896,35536604094595250968443156842616681,306681029534263439221319034409441155026560063338,35988370805846138451123387977271426370606955,70580908382810644895949970020206,1390409297976702800551468345012914462873931355472511417484154741,40242687687381390667784776989448055,559878120758468183801602772959041405,11419337388782862133433679385254827665741584255,11096982845916885322775912709646478616554656010637296427568631748482,212686864563100137711684613937781184387,559878120776602071095822210579634052,3644632099475280368362979760005,297767842768886324823196557418796849030,317876188716927786579340570610501642094374197128,8425041082045989695397926793,44217574414771062262949809348253579,8424816769656296485252339596,8478009210553350222332925839,1038482426519775445096338,20712726763868871720217707617002448702115574643616225175,174729762952307766809172572599971478836938728131955062314908,1404068271352912988642862594169968091761118463714546605216602015,22068053987224314990913578076608417,11390232969025203239376794367133711933379349288445187227772604487592,123088908409454270379,171419572584037446695414890762606546130221596601646825478064,11505104091682650103554082467800193714540838900145120804332800350131,4601143073197098299838614790882188072884,529029348126754341461529853692057525,64571188210913269085731784071095,120674877847670691768,8262800934485543349654034361,124710547331526498235,20188924577049263777469987118888981603630232054463043520,20057225741506264789907499910172464446460182852278523842,37692564055630341990399714064117582786500551,70581019603985004606715928287178,4645012186074787019535572801483,314843537901491039189031646129486709542943201231,36997413008231601166673140751898579,1041729107541934894618580,8533844848983537246489581526,96083385616087897980339327034881109048301046115958636043090860176152546,25962752021862366913267822138202084,96083385616087897980339327035060795418404746465424113144980700807469040,787115095075595762797379883053358547271220485996407716251959074157423925234,38803182552382463650454377494317376960075763,4736716620163874957330856627724289185780,1048517509358860717889525,69909257002875335211928843458551,2415424210763712664900197061250953437433021700610041,420274534273186690109406657339015394428400799834525036978131275818313628389072657553407]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 33692509243976429869917267278432850485138030830051924179628506855359307573458042399407854964469817364212241629778106554814666398269061862833001359746124858527263306587257940448672907840601001055817377465918383093895446972875159080424849699156180784100831081973348085880080538922944171995057578925556795379291478825356777890043478440934692217068082266310882194447775446502147904971555805354642116441612742133609366343730147239815695672656266087037309311067860377824243330540554776125551546480895373297452834911332261719490674556932424552871499531197828683695737891998716398166949712812563292857619171256177346543578621351611334058957332173705725060544093515674734691800388632923909751711539063267667398663951526191951337095413992497896558289285907955139780262853246128589506355797047927264845189323286191549301585388917096659977837463164264095888019590264344714625704217777539854135470955796177829647294523396647446426475137270317082762898574525736948466581208554919691859354075162552449545145129089636083137597711996741624317106520050696320339859374093365152942497667063545516490866203424638620334675377022576678420257232194742939554994563012135639327065710827031462102032315975425047631453899945205973600129643771634667476255236528474467390149999333127645576839326880574782676591710994455060898310853742261322269803323896440026500876507427552968631826736930605336826984854452289685628265899947758857489824734030954142515645809487568698517100629220764186753729893448554592236452362509399968402561959679121766470308980447135531657872823032549131644538540815631706014551727054171450970314591993347038424751988085789870694266467966801395220793081500495640720788033843453001818069784901778896906964447051253637610097229382131325106323031800177248908388966885702482880427829678752644170811368734934739666713401729902722464826712482104406320150863228226513148993551201573482155142058019590690918427592142057205640237126581247353214332966467396782948351680833848638410634273178029425409562669084516480531044590928428669319354316794852783705053698736786663705549434893111547056710912038098026613294373351090345779126004771477620797417758454314859872439002865104228661826493537236568307596789255441705165051455201310315034234343964681878609927444462699539008234052131499996453679710845178460167692901074439648346518136552585502086112437397035905249741864475274319985701316406137253868163341798663166951993250945084700718840407004088885013704158518037491683791286116316406008621860610471922864701640398875346729085423350053488313300383511610894280543900415323386917813964577976475711498911434359375401337282529348674437507263420842299030406265666858173650510993063267963153556481706564067808958060218197644046968391804806136792575240730588777590130794453460275091514860024000958705616007339612610788443055187974545327497250896074221403490203612776518877770145145086576059779296982935260722248048945810964821502803373608127513689653936410320779505130644436508562307980737334122586865217177532700090656375847109158446545867120931929864283350353061304500120819484390621555043753743495050426405238933718953586333729902702567786126057780131442893208001642087354067303652523281566888485076761552707285504462581828649406775105899671015109498633264302344944686520805547158784991458862011360578347641433558366715524734917312796697339078871534290404414001641634073473657322661704498026361980096284480654)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1390571786530375313091768011195308171071957997720286677224757260,294817087559744044396636871868980779003093817360,576495772315336434556851234006439953,8507248038050211569595914345,25962752021862809743211984640284853,65252272841234244872074148288695,38803199172519208186006181361863183881869496,8507248038050141200851736771,38803245693227757678420338630653635521321157,19784839833922971283777478314620176009991482971875547371,28481961863023375999814502011579053701107824344050008992595172283729777628346943895818679195911,212686865177129277234371782578858367251,25962752096817538724896699680037140,68632568400292698470209101136957295522487614384317362338687243971815098604123710634205849167725697355,1480962033854423930632692080680104357894477,1051739150345126180395368,1431553169151302575690027571114899284953484228738580950013811064,66797440565925106888756683446748,4646863663891627600460940204167673256414,22068984958028705026257627740936672,562238000335197785867952956513954164920195498365096880585592804463306898764988821769200444222850518325740,124710595710038120942,161562561265188049738157654942696035630061553741373559118330,772093265747469669173942106568912687446941702467715488873653646341469411839]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9828413374499024379359928763886470984710993473349805347147609132688897866524461674912560962540976482544842982183547706227358608777260350007529702197839724827502745662375615103562558926600715933493158443664384372673830493739185595434868221241231757485794077927345532678647970287462634614882206063650062110287555190696040552018114342654535025066380547089764850931309681415366839437394339105519953118511695931645533796717588791696909895569597265882359516018788829949161381465443270019279457778856128969531199188554240400658398324694564632810731355399853482936296774871008324360242818585410028192005582041340710976266667912189308952817639695561652612734642773246509230763379370410449731737012401274594315542379297484535832240809173851021825720261562266681460992259830654307797604333218435579513626373033654117251917891575198795186386464981980068191052613699018899066174179884728541122830469048099496918383401315393782901700265370535863818862336400718268472648264842537562740892411678127041168381471634222247670508112195992455350561086973897465142146042922246654873526296888085378950570101080368960668047299351164651235684294760062352867695157910838538096167524915645718037813311023452193990776005306546283695494006540389330832079190300790318019745012965019543396545421799645317656180280891148600472369363878598646581121357128797355002918110361542614356325478934019499120513676977631819478705445475589000244434792029573222207715326884160020201473180780140859099019269919953307897797819077496006341018404615249095449126711427622290977099842674558413292652796366926454541322435174331215511711130733093746484963541061399809159561599741017364348621232065498844728096893219531194047627204198671585364816474238790168681618670561958924766344938681125333344810616319486778917597197296355660124574354484745291367696182040024701716672401685514668018307376063552671901846712009461620348017415319563078585919164671781032348022755367615473214577557633823632072980786963229039560532847653823953424309017141897170451006139276444711388702048547625733740270425314788673804784422327683004002969411085610184324207210358601245687189328164785765741931922778676733794236998631255796052296982525788540375791442370307037106517727131668464082049136130453699272405787304942769168820052984102811530765403200149639534135547787155929051189309943026291929852363453750788092975479631510534246832090800596692734595959563772307605295455848620154873848810014703414407509997342252223896973384886305647030962641370062280552109103636490256798274993436047623429158453519937726598725620442717629771833692168056850427675110591815068248171572341418282971191743692452345571696951969079040926617710581885775913912489718526890706814574840741514638715224792342701941162280116937656347348291279796698586872209920331473481555166658638156891769714924270861433993996435230605444112)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [567245862637950685594807562069449220,48992323210785191931294764892396800363199206480718054650922345250993173415256496659,1782617718697222542959189484115718453609182525315919761297714336731331194019397949650657923761004714547,20721706229928632791070545782508052568201688648174312030,69909257002873137187027163322976,8533844848983537250784549473,19721992341941900602802448113122073038487053843923311210,317875807621280274473383282847491917785927817952,36997363477330665144080502691764980,165381917299370792022037879347775540821796463930153667500832,2480544850170015099354787760141533286274964493212554,1845983222702,8377999072301354793726696916132482363584570562319411048078411819495321168153795360547340023864294,8609147740068509719653759834859154944555555010723527112869339505224643530780595668078715980833364511715595285898042367]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 382430368215070576858153145531435598300442647728206584924802615032692836905838554317604071831527806609192992922243793669850313716660421368643295841140112311951084842749997220472090084210880627700431308099160856690502144809200174347263576989240880805467005698941869724132899924430008624122123295745258954610960974840514155073632938710650568430716498088671471017026829135275349423127049713480859079066119065510283440334986972843660515314444822951082590011024368792746343816004746976579106402336190369399070856435298182194199973180135140389665165659279570713872847371694826665124161213314824577013696610544119273344182002686459885984382393997940082233095513691131140230986137401356970695863615720296733974998718782853119996717300919951006127956548342478798737193309008602046089066629856488081780444398206031444238615588124448052642698271462264647227386696874628669759400022010048973780580567625816908044922113085896666780828060821773724603616079459677808175837709035915391540176879708815220918845842089902096957574697106054391878038619951805528826417617247369649292715783174360502553373709774789960512545284294079361318994253192383454659678717334901829810556335875598825140159163523246416676326106225608196682829608550554051910894609061006889449019059821947863970526156286484741848692575259212095967957138381779615232970983618077724513437612097271215247197233167917481035051065980857610930338672926101771504563550350605942481282815248238047137921678326028228693789337872602060269952502376524420248683304389964476712664087194683984346517414907313099535701419900209448745223232532369584447806710797158236963324820170598126139820426879637535598211273673483933820768467297102118507136989130865158809004713308777240485009594947022966539925070212562741761545413143836740745465779906244742796070620937137770691336897336041153546326401096700157191975090119530429808044162694909020531475592158571989327271685280108286128698192035095587775122681448446081192557485262897653672785289981676606206433081003912793329007836099521361938005350354330171723235843052495362951726923399450279723066316679977673603734369224389978388313368930922303223780351928229198269507933890240384661949678462007745127747001740462905513558287696547169330793911030016654394062487440589498950413810744616479166477698865851176961213682487291997137125232518374255256087347743254162792012474151209332446535617082961225413056340601414324836457830364817958997021134508640367581972153504735292833688310872238639111523680105488043637426478728947377291529208438654078912488645250825311819957858105957024012536173468635039901490782850531434106469884609208970324333134581810729530364177933436230296479280693996229008051018539675098678275468205760408241588493370100973462876218277009667672141109224462584933913256806974607294357321547825742381306047445233700337261004445470328)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40242836263157024156127160406875305,69909253366503371418209307630904,960849641933432878876581883946120675727643201126767968,169747003367720428942357354767622285956051316703093252529554,69909260629505039838295317290389,8533844848983537250785598871,1022704964880536473843590932145078413523507148720631231430957664587716596271939918106311368164,8316000163838710117506719205,225978901399467791160198382917081767398,578212478032840907416926284342533607,22068054025910384210657657361931752,368199765975164748620282482961357054984145864870698475,2967432401262328474184832146917868686908909,570911811031785120832488057880518128,3169280043742926342063968493042,570911751599765191739505286534176245,343615903852027070285589506895770361335,70581019603985004606720223256058,346276549967455585358185401227994865148,4763902791749539125270043696637,413058004686366115799769245936671470960024645572491752286116519423]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2992679514743802649343672364174510957065829203300692918777556913202529456681499260444165152381123265736821290906203684070012509765376021159064606176672279853210103707230723648277553195704145407952455982400817849471270077372996172979645256562870493000464104716181979834701391180860349652136889405943614140071015351308585783057913174270175935119621435471656454129269559298537258800369922135046902772388596254816348081919436649884154381826084639094101393328187064841766216354591741569964490643051987690876711744644517571058332517411145977694713778304204796947394883251004029581822772980797099148713694481495791368204087264544669471493352377571678140469004277994610467028368632479964712731473419328896763847029166879909083204809744175408059843978859534514219537497338671987874711960020314350986343415399110037896282710397858940962909920535621049457365738654741127726588724579025463767003143939588358863473048362177999890013288333573091358691785312575480075340851278047802862602927375177507059351341813459271419900483659011862665237255793041507969916667207136533000431476134337679493067370025308362536033308904354143613107361908857389985559174658740722560787653781491334061783172046611189697421397244832879505258300740224815045076701470297641768166184539426670821518751896473354394275874385386874193809279406412724557696620962134320817017719309139162116504244722627430586246712479068281603180542040148077076528884424034620493577597367971597939123697619816778627687504774895544036965149578068390117077764646213515896197039744928224032530629140818545870043210139640948247005296193160215919724368037774918735360096199607918658170001708207485601437526373120696928780990203510423332207256989800790838411215473265994984105933625625098839109619871500646359584116128561315798583945918834364830673399310483213058399281768053612340244003558386335689317486790327292707698869868224793931397086553458734841315949068703307442395508887494811452807627350454396780171300807412087851654221870583258168272298569545014753921663666188538033454782281673380438178669147106952290044935686259192455114920335288732802842441488579260890638914567611266863997573105349231194898259323275053490570767214159427934409013581185214725075854892365496334506758671892183731255552350959858655655526998511317335768980689632412185068615754071341027821740704891882269225620956592524960292253761283539106454163887689782434221958508889600249124269349247508634291075135045391834030055892953072935614615486427878574098624990955432384964564530482658676949614069660416346502278497006681657753220144776505191658555901561747055271669976815993095560184473736295526358423709366026692755083490488975939514097505398031823151173194605356800709456291497094313622123655815382446038778378637081662267055448919411738138842810305700335380184882060545624246271875880587817327165582565633434366804799080378857553535846544041837304)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [751348133574294689969554751514665679442608265607683586,2918428407213271075427886747050593991695876,35340325066742077302880592124989790138769482068415160969949552767923035662,29856964820279730161315023364267536,1345615899992978332524649704321539165408533849281548647919623700,196734100451948944288804873913742073366,2967432401262328468139464476502626952715799,38803182552382542878616891758654970504027672,124841914658268612529735221209116017275818743740311429618036824290492748478240465281457689,7879799745257247265131699740,7880733741073656192465739297,65442650848543003074790019931686,4480842665448804071271954917781076549162,2463369306480567638752617739183175442492424250826291,35536663516926800410136914683993652,291119349327285688964126331931430329935,2836710126865199154669524838850506661437018,8615833542823565050775150172,8451637450077722649916710553,294816733641491566191640271600601482674938420892,294816733641491566191678961801639730671379390110,24015403003335005581428613681815201,21128776455212704678148909593861314314544682372128349862,65252272841234244744523819818664,1355845140935403475401934685164535746666154,4736714104946993145761260024629029117632,343615903852027069252409709181450133190,29856974723800044570495403303640775,29856974723800339592255804840255177,7879800040531506121725288138,108521983175888527780799955681024163878832344407758,13364714111732348604591701054101844184423554263557134720719,307072032952570814113705351774661451473,3169281252668745956693143199442,7879800040531506121725288150,22068044119972070678404813124148956,37971137020589300861722612231446238,25962128085574571766480591712657121,3169205088866370713557492834018,1807715524806556623569712538094175615590116,35537267702999088503080713903087343,2480459036722800792726920051319011212980063989505782,334986226591504509237063673460664573687,300739714525800978816941963495115880513386159866,1017796322570415821774185911929627829851608266529939212,523859190958857081811166617029294870437107956327816981,25962445012732919394957818661871382,578199712603116866558250497722916661,1417930588632143773746553918832017688816869213853719974415572803,25962752021862662169265993644678988,4391782523769368449924198087377937342292,38433064346607223384994553680562180223672151,128386126750305492824,4736724327786591513478630894235364532071,65252272841234244744532410277737,40242836255903469238386615511424912,362234426592839871549865009257445629841,6261846796260341798493641655896546537097142250748489241626907389385451350630296,578198365717096877491844785788264345,8615837084598515163938791322,37212286064288032692953225855205248040279965,92133159015133321715332926978118495119284626467272100802576098091179938,304842078314466085972444143908111385219104350119,69907469000112079358522633068457,2749643709685561103958167148714574402920362,550772536892373956402549238198804396,6323361343667615016671136784295105184099532652236456326461034589913891393871790,6364974125737275524401482607032602400984301552975670904162714659166735174836145,559878120757253355600389289494290366,727613090710917002097443281472853843868483960855632344453928372745002917852,725183675996846723644266247409332330909221170497428368386511164218225565661,5899091891696603292632168709575070325005133810675786730493685016482244714405855,774324109985995537810801709148744752130673066379281520659268336691676553196,11169735358344089784498317927186521731401969822591493674860814639088,4601143073355558255924246935057416069106,570896480361783624690214555511234549,68906775837896760769156356204738140536020335046701350329753597777224351083457807193677370480947994623]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16200011137568107038273632994610351739422154439204992535396222604807137483789720875765694150982167997628933446891810739890839694148800209077222644265333007484583739009597389095240970687944810637457984253927629814384976574025075115848858244421801504307371423184968310124540546459066571829994161716113528892981037554534501687260101185937500234436537001023505496120301797845989889556042876067910600519071332746417216946833334609111306794042619119472333716103743934628291530734834930110430908846071650179283132876661396563507771452286830983082731366497959137809554265600818977692924792141831469323578236021982652162495681462054763168123846603124672761446807980346308436039941267562454504902608168806791918517577853424202386889017016724324219731558168987226459936934170937115949768702826765044072431276854567291249828006009051780573626195649160889231390727341161042558192537496309337749883676556344842936813670134516393945004542495980224585757958697727132509058925890352624725523212960375528902072575817744908388787749854228792015845818620435423015812406725708901908916209045892327255806279693223138171077909340799142030510761855294384468523712674339569074170689678999577358109829216537616881656024075461434364084620167844745414921359939473244588252854143273550457240108700589430729625243973443715965021419445879507673370449387571931063565931449037945567485253710679802777657601079218769922656647902247566278865331751901084689242942303993212792196173765218512481552465677809329796893936962819743919182834119835173508956033318407651531450414129564231324362651757560106985852272356558358666917485779904981849599084985207853071407810207529756926561161081877811755167513056661059189354739692097220827197962306043193461280915696014702024741973814222311980750725671271340751412979445199205458416216190113930793745411048601344051464993841097805048759534937321263476142393946851398296477433092603508561816368649448922308495004238963393294365458401349282531501539272164908212761268493872200359519195884913982986436923183173023856520711395968399938055867221987437322148104344832213567568481915206457685312465849504791417972828144002699070423918793739488366502528014957496727291628951464913692917348815496179617735245873004336425601232657418001459258879655921675499596886986328422595147905905864017270867271097925317767328049585906918678850226133046970270440079879993856573892318273528674960450004894620807011242402966466996054589972411184152377024161759995009927933505486158700923153942413258162831238924536108286087804926027705221652605929716825378538620203203339559553811491150241883133394701329311639352857355638562764652360725963324626568426289888544946324780179245214889728692122785548379290517283121626114748540235437826742092742797820703273856163115441111528595954274215051428695373433528093811503572242357519846485586737578069912176739741536882785780206652251621667911726978180598273857348638206556675288101366851679499973269465817412289671139160916097175496039969141279242361371094144828437584829205313176076370546940463459689869206371462100637520259023377924778374605270673837798045182225546134934149080690061659805976029234312335660953506670570370017656896383563226205010497515387041490453899619419333625777487583867990901735360579323106070460345878028)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [92132864851464537567327490461101789066744711287246316353447204176896002,36348613619248818948144110744543235,300738741192617592160517623338928032891699044358,6446390438482355622563890943405196764467855222571978458961433753394646616219682,48990582713594545582214548173488266847823779239419749597348816907199302483950280743,3510619965308232905785654192245959097132083078928136859261083930714692509979468134667624578,8533844406189819802496540804,2744207168237604954179054179958369447321746,1484768754816504719983741172768680247706303097623519380,11196286375336947703620743047585561302916440293,37731153533728656358853026085928400512332425258401238177912582969290286235805328205285855684061034714719473213696,69909253371225737901083247812929,8378052046676631099924155784269999259394879533025324820978562220890651012660980788726976796008775,15156421302885662505075863624147615535079538076954639034868636566816696203188018185173095680340580295090520,29856974723800339790471362243764570,225814902158729503913465599875682544906606552458231247844142644425083175522670704209659403345961342,70739834074170255880374029197197340428450462358301957745064081429843039344830621873861220031881922599051973021079267549695]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13684584846821678276952505687012949985379716485460248560596163587613964705058600191414138412860842007029836746786658508531635148412726667714962803658975945472464788986479018951772716448934290998311658442598421629916164053763819609707884525288207866481036469734340032631919380380223635105384761979451277001024314756723623979244021689021810264806073899305380740737600000151535562561914161479224415297377790283254794946868675166446260769734927592783275017211211862165920090826037366476490448647772210688187340583734802832455196082530859211462975627518576954865235774474085211969633252644278264398258147052745450247972160502788906889564341995156125477320446416632807135870453200879355920739909924718640762424328292106854561036428081220764543160646831044413629426970227250217831879771676717488846865202277559646212162353952951194118463053867604478777985971208594050186526113273473241900589372240915019525958418571860570071658535842866507031255762210582506375332784407491829372767670963201240976620292255739710531848995360832973234590609231632811228549400742856600137670226025912846803206254656889734546837024830771206016325874542570410900474142942872791992318346935524311348880705861388154951302868899692725585485047253410397548172597054227222372468959297423623972434178468725366441929670632116362067828421761881869734189623550233424563924210513937946431200008128330252689565350985456785051273084299945590711341219494785251599481789500401638555233373446629034875407682160867397437051296649708663802743002568783709675441143200909509805163838363852757531754923389890933709664222635474059659866937861552588729534057281598347792630469824622576502560716783617462923200387243448771604705534613956564584267103262336529401727932305938242442336242819465164996378543731960695436955483414483510701550846959089593769102680761343065617017848037165929695783301582467110485478760722858065365679316300988790357412010643503579871275697215985496948929667440499365088357704867656877370690979243318490457833361605799319634871156031717842137895247427989565001986052606841724312007250952164540499413688698376635503547174968406720149140948357939016752920577232188084361080551290375918072632517905634898410442464102155239028703007351178278934536433004774995922074936245930070270558498279212696869570601213351486516735554061282329378353179330149058443938996322138018929564750023868101794198393629106136803779379259296143516016883062900726517589917158988688431384136342162336064293001128340680318195973309950578744729551282142288717112180045450345613391814606713008745630452408646003046370037108375853210549224632643492712485446353686261219071458881934551174519712224046203250928451272697450786901239671695638780798971003474646350906629678094115717237078038899956784022096703086644001735455720459082921590938425590)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1631358829650352800327723979126577397204865651989127701,2521466896135075062695689343867439253848588708323988,362233209648263652449639572422368469857,4605853702847335796942259055066896488967235055125094308486993841146887410438491096113336214654297235565683560,38803182552382542878616891704591982960976745,528966688551307135570590763212448621,1860289495727393897815256048718950925843156086998666767333392782533444413708936048,4605853702847769710056115704446587833673701798085860460210171313275567953260178691563346777073661999241601924,38483127579145903020886269075701460503513166047899444651033950134717555475030410653067658466250625663613895025559,169927826979372526419438113445352565285685921301279462372206509565757582850804320096208463466831023754170242068432158550013354972,39021755762496944424525664883069669451469605790188210273537867628823809761816227715751606876149958774619902208442661640893017826108415]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 550105631496055975264779441699177279659601626304477829722068398999086898595822038556996456227250741968647665605266648650734226035359261311316461264289131053429412057478818420936493652577157901850214907970223876021935195157244209536236974062340337476224575525989842656193643066818196726351814705844891326361550017392086806257645397743900741927438214419262527730631005832733469385617502693980807480551042879433086950344775246966185194805626869677577796268863738317538634458711908199041111343488186843003331814495275182289289961672012598620358229726720496508048175679282345509248729440957007282409843123378227615838969214965040813616513879607916920497189271786955781567071959731707228594321812438763062585539992955112400497546310865661032888816256098054722638757407926709074753800850869940194718877880913893402706756318451162420099063913110013579251892084926625585450243404997236592869038730573243568391203210784220225475371042612507333779260993921817414115508779602201299689507082811187821987135319053949718557259149599781092321940141210755054775112711388806147246424410100730027057433854478305485841378435320526525060996218610336486559775593676368189790306374783740517497977945613145821018686590694307439810699204195115862578349026712344723189715745625086065365528538860093356705802682121783228832031285436915802408591208947297412639273236039152158051576267407440619577888481137719005636930382759456200095868086102467124646443545489522756465934528616150125169549928144078530343837700537653008225824144857699291949321891561270169356983110338419729148506020612731942079354471099379999527191505575420278094692566872512151907721385570168801781597316558955139955984825291810635576293580314507613755018550552917688404619229296757699341512501353627307227721424989015898965466436852864758959276092745448742221060190407003096154189675500512825543741135450919140952073934255124812768852956055940509583398376582468927106903070817447783660890305790775240959511611894234588281029895595600735232928815543853329738122805984891152180938853337852448517001002335835727167200552575236204934284137839186082596116252965105151309007751209472929317416878562437909536579441308914534334444786814045942901738688336721805813948115848772518818665357818076621630675021738299766678026852206640039851036722901944771883144784879402611096196426187534534961704933085165711377271820604411761306755905391088381531567303597356203664740079897492123931865007607024771798942030100685928190746100977143017806426095372953361339260513357331794216848047282588263776845059942506941028932232672055845701737936455308445570288215409005756428028626828173309937561251555162325035277899126468362702969328004165497340631793857462218858371177762394705536353288513962792414325044083582496137087445707837678478050619159321364421242167022414531944311979953)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6277847120231768024639878727851326128492172736886610174989,2931567749430542671314674820110,297767842154857184857697456816582468630,52304903301343184140576417593161082194550133089514506622350402328734361711970198643,127864243396848883770376392356040945481488689080927792018177366967895161844488823876844963188153144930048517236,5899091891696507852363483276039753237923570927975718616120767286239021953557621,682184963428579545644548729929765113369752113083536522958435192073137144844921346556050829708877565553505832683021430,5457333041481934336442048033225885697981917301913037729617814801429239254462505424736731902934970236851993284355341526135,5527941436585873243190452073085343053920620194685711810046778143209647587877028426152386268063724005680318761713971340408,5568289090930981189903825810147890114457021847698668427434757195655595206971041569818474476708726159296504748776045519993,679722338041304890693781289923506137506934629379132432541688423735371787234202770892837438067947258325955418433627259,690804152284040837972234769951671528889613306048950839417048881255315896482436361377297700452133640849932282555901052,6446390438482260182295205509869879677386292342954915837343705931771182086988925,52141868039476187054322731605070937432699853247591107751042562852698581433692824702,1037271317134167058091226120867203504732643818527019997615136347486477696935383332108857872206410453726122502890623,126620033829580870743411440799215627778776880510362102621992811645086491547264046695377369155121852967066641539,48310539389355415856838647942240200580334406502057742768934243734759414897043416196,5899091891696507852765242313027503983464309699718561755867652146181623181845637,1057684739227219692666796659541651322454873501779514872556851752502834910444636981423303647745226391945966008771718,4594201648685261965,570911811031785120832593610996786320,395759938677599566699222203942831723154099458064853040430045235231383712135530980418705,27585315107403574456169878897960082,124841914658268612529735221209116017275818743740311429618036824290492748478240465281459347,3442486681920078568633697326651475168992813731243081692241632666122307645248088200590763156,3464368904322109180888534145569935285957233801878164991809013081105606663116639669114217621,15960489939534862541608456241940830540606728074935172672095383699125031911780749413966364267254545498875038,1037271335533670115081887710596591839602413563296337757598723142892960640001594193421972478141054959258778241967269,35992595757355279197165471778961212500452519,8262800935296569551089837224,19179936816872364731507474478789919448420689067,314022468434757270052756664591635897305950280834870442840148744227126500078687627969120058880978326534591687870751952,1038482426398829167846609,536106215588545913548920349832357075,1345615899992980524955511662264161456068068670067409008961103060,36711272116292281423747021041899271748691157,362235157135993127840170233060392805590,42270086665949168134544116360848599,24015393121575798863379501210182873,91717301461705894771674126523603128642096358925530,2693853041988778158984962548955,29856964820279730161315023095768285,35536663515717579442617106156463326,334986226591500882459604785584353846495,362233209648263652449639572424784389344,11419337386788046385995905067534283300813939937,63947655146344858619527174930333846488904779343074,30600755633355940208287539752824830126945647043871465400009337494363394230298998482147,27569369745625592952932668104821470933714662495575527286709768836783951751279378221456810943718,126764632968600560871,69017936546041208619382311560424,26773998929514030035090420015408362,3169243775968373949579543356653,578212478047349197843922551044613358,29856964820279730287415812662142192,1017796328190263517451947144930920323470850181652653298,960859507292541320435064824582874571039708229999109364,165362955627686440755318021663345978882453020945270213551354,64551319513147819960320678536443,71212020332159579052349119075205914643330541768941393712906767359411585948815819574715666698365812444420585905676345255167,4912451969686253803995791795458,8533844848983805534306936068,29031961576633753957444774340799910874098129190959027213106988274995528913832785654019998721285,432609954070112092406277678682981479010941906243083827237738297198239295998550907921722,570896698239230686653231712162653499,235587985600253758570587903987627805361334616971024712935048373819354845747791057091547486541161792,314022468434757270052756733850859092678477213962023848759006219977051884720520149597895336929942518488039698106262850,81210061156641618197145935124151332062373219084331805877038534700561264197495969697788338090616661372,29031961577119591647263838558099990631238450763954993999609400221049004119998300071975584900481,334986226591500882459766915170939184514,119611205093935204681663802351294975184134712292971588596183468328794368540912649181542416787786436428876064149,65756955406691587071061907015716107035433870439376296906791956943127494160244722217433789504103853856157205103275185120756,64551337650578510377358805018102,1393962083348150204479363436906020297516538,2941540189289658472399457527295]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 155800901202661777058490531928563915613737898946345540287979832416553676531919607632811016874626686205535218896109868793284566874942876380520011624482546564381261225723446116117364826052177096915040643145820801167916539196858468324071658194630562923587891793493286179726663427368881954411561182537449829713945929203874951636365308617854466996551866933611442045807729200891717510465430320164067518641251390283936098034663620189783303782615790276792153814685729875372358595929391165212369361436763764574624699832265702707811341680845482564637863913144899491477728460495842906645685730718142145639097568340099786213936139843353301224264353743859344985261038333066849043649029718952680801597179292240255129980904003583628852909360318840899427925858853366742538018664261954410492459089746047910112912895659584601342426423783446668338813438358359931546648571943385345926137783887619793140694442449007199331365584625143197324263341763957853419931368609941092395937596999548786198804854792481991325037834469081692464774189921270075870500783231311371818548656229144801092540186314327127584468795845105290095367793963542980010649256352280039576108494734855031393064246321237261409664545449440169635551326676427297355229675859401969670965025580821878267595780589996740123343153164080777275764120583806697386515721125114184887461224945428309769090427717645043211775645630658082035414473678444627502228719431850049040715804479843254993792015175913503322084252999630173859041897140297371117255871195715300606209519186642486256529668011342716823963439485363191000284055647401259705699019254132107588244622640685051261860655628386036069499993018761735109468990469922261785793663570865479527261941637828505456369724154396018175189739470248875756338758085020217927899543306222472902048259601587472000515925112013334819773068941881650891751556847433412141134131096652028621157569037828217439495305189858417858130116589731415133164785469052421698020081870644936514587678506785083545075172772539116969457236213023723002664114477085120433562645887373216405720383911372649623196255659309005610165807946463667226519070481999645750025076887633145160844992435438884978829924151454950997828728142166069552326721769393640871301679211116441518243868639452642334193300708440837002652643580801089683008199722307947908719443657686393220630896647544055805852734979675837722269007721411239355563407875910546741316106648366524429100053905245493463415073660871264499617594957911830302482948016932910268378354656898209747022899751517124178424455945764262191878440615416470355034006093522669143725723332530608517628415047726911834928660846711193305101499774068208623777539243854849332200322848944577095432971644606376921659752170677839701920111606077533537072443235371400255161245599673816207364857436146062965078345129892355975704857170198626268431267646018236453352897427248959661202897764900308998046735048720190232641967691953901884295558035544704697070463230344747993667242217611179113940224775896460015195189221817912960670673972865644444031167321344936218899061835795524662464188)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15960489665327433090167792834538953687547694968006852694567202658048441834278790169605849613053849845737105,29031961576633753957444774340799910874098129190959205640873232562836421178693017857750818989718,536169201977744753697307217272874649,40242836246231619959664590447879835,1948301961189188159215324864877882053862990694801611136490885711155462667715667665410716855707776427682,68633002366367500725583637483672808843900358078899909174286099867111941380591627552751100500308502182,294816733640162257066179463830222065960216536744,294816733640162257066179463830222065960216536753,423078719986291304106774193941329376739356650787729531190481799917597241027799625606836,562241555418751078474076943418724526433684460507537401901516587756413537307393860766431378184702565394104,1948302061325807656733935107473600608146070416014243795552162172541399772307749365131009164266623313594,237829833321792819225914124279332616040210844202864858983119218850518534193433443914207550463125180,1923695390474261730209605420953451272513646897237745497510474806008133757581715899074945075224430880445,27654925256631641363127305068923372294505623726408296490748573757502202193067654663575083001538,3354343666286278717023349570543787855618382044056542384261875327451716137545874707375564484,409465779575961757125618345358246133296773911657937756513584338641726468778291005335238,69610099754762219599950530869852743252914610308353114996436856523052465039265983490035226582355880561392957451884786984649,64571149525287041417598193477329,310488510130189721744728101371626405939365465701479598862225066326703306637721174473550626637563401455429236331207311867573661004537636570,401284403339866483744649423740361143958807290137645247885762943526940900312979488220893,129130254632875436713298095586047675860346094634597288836853497218711627477153120097101329589278461699702236895,35977523641029924589416978703783980343338720,1027319037727376366287881092980816664098585795644818724474805982259631187739113641044671032027298499800378762176231,6384875891277244157785207225727671166326913232074675354371451274137626631841512,69691375927707477293315879184109,1041729053478947349440241,8378064275358176847379196041168663880951516172796234073587297022275919664784528841227482534356725,15962307818293497822394100337854343673664007229887267988108115144150394398036572899464418069805063437657846,1071095871470286633830280950283147488745871266435992901899905901241041546820721188919398338243651368079729952401144,153389335074481011701438509524210727918138501676466675581921421993747004417751341675512510975551055612,25962752060549764136457824438822655,35498362203394505451645706585671524855949057,1344015915425760956764088717388100732918826883947276059,536169201977744753697307217272874780,15960489665327433090167792834538953687547694968006852694567202658173669733151981786743865106220054269241120,1948302161446124899777541535105810300799989602721966511311554727237932366870952730255523938753512056624,24309140885626566414948165253199162035877816113,71879657775652450813849499327186315912048710281729984189391796790231444266424305407401084583515002978327902196463927666528,1855890617977457919002736657760055760585828292918748174220588671572926748893586059316704896203140212577,226575596589380287151637352855551599482252081106853895332553224886632954985652957569872210843248482,8378052046675720347887371749504820214683117849013349143330960837209358423786305561979835260184419,1220729517055303580489265193533238843358136366082136154601390137453322166689910956994749630057121365206884,1850149084824902513186926062470304272231641699868533218235572766162571954989518208309835365924785465189,1238647474992726014173724731777786397583109530060013350880590050261032501659352244557796650003294222133094,232556611241352685353604149135761365731152215988048131263417488710040524675599530428265841761036135,1240887219734903818384282174058354841861231175557248000415490039361996293530532405503177527496565829248872,10073608163530825772287724424020568229515396646560245290660257387829675305774462812762841933331915254817466217,10147000119242508060659270692670235011620886726213630286619860230690056837809294326621082527031439276787214186,228110935049175305328690915592254008714774505452780635475892691576996744423860181605363111646308203,8377999082248365897548368466464608035055030571073607400940631628535118318848611801888131511330668,232556611240855179991985716331505584783451630443050177386973533342807214648503734559547071685306221,225848276956164857425953016516788038487762328652242001798443326874156874594198649554731586142971758,1211770538086592363647035424410965066245649784093197556461790181049466999205190313213226120084034936743791,1256565432930148447858184270022333951808082694037890547159789963068742836628793532120843669949467079059312,237829829235783712463858991997742321281840060843849069154786315841699246391660020030478697751488369,125405155972580122837876109983009846691611403536071726942994214037469207748090574124929447408873612947220440946,1027315771785347196426048559171861753926782101309312556268503845484731856128408290377638799084583826489358227187571,1855890617977457918638486240467842055134781619148835129818970805831595467226445924972973519530574849908,8378064268892792648843323531048295955489080546592805986145421918593620321081648119531079970432885,2967432401262328458466435182585465026750327,130748331338362331919473329694330969757484822984004119434321993654009700033881640601240651658429111013486995330,36348613619257083251618719209006979,71879740273602924514790350036426525587740114667434081793825562394565579335309141562256399605057413406821563111503877482378,401284403339873551173351748488436401580974766550018435510649099943995304792074383108038,130748933836260497592384902928510476131716853007318645059899482430426846290987899691867605910156804965563213787,8774410014146792951912863316825374962734564474392232730857538278638517326290769078343978496858831459504373987054561249,1948302161446124898927609073369631455799710801400595877603296516594584124331087750424000301095639427046,562238000335140744881301161736287460140275406766971891992636049076973931126298567198969118328627480602602,40242836246231619887554211526125548,237829829246228896847712591815975092477014059579625241563412872331814301019944339977586713001306096,1071090330323869965017975641497431437343020692639135600911091597741265193477264165577985378181040193659608286472188,174210701964861724837406223174598127284726880187689660950527]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 44753305714555478408949000596332271708730639532093612598429558823002610867825432872676510532046705080692975688434554073346184722735225585944232475979324223907855248418946079111651859379461197186230222477057568814196528878140073619618889784468304142037721751467868419194856251020127635426917066280548197296994372408762573335432732814130036964605875179933040201528167765794522036417391287430858830284102529063405601324261745742253976734399087412232837127497559122959714097715453986598876985686730821742747163746036788802598918471247364787062949705905014913129977371972588901823889713189886814449450841189841749250057460183462286021789961339310168465583071022336547766643677688526685636946481503271055618154753829825306083149736773536767326212099022241634657979933795408873124571631224821507783471138322358432652101251111977008356395312177482224918249560499833058631666410807345712264038532512704929270834297996686854430028881904388566054784134890442876717622771459147660162154145418067464569642494022102935658757641177021418280982075246009969747447089548405604659884694742344846065383598800392550821840657515418246495635715755830661107150017346323220397577555398117780367636527279228565535414765185961888428966623261718831638385948050630680021575622223526726404450897712179903097588760344876481387757725282554068079158996018780136256047179623404522372806979416279475300430404614769165666631601565388600333807772662632355194738838712736031635398373812353438593615082405045707269205363019551260147290654478806659663010405995152079943939165172161438942592075602213741107775444415133539900424954559666246385523961900620375241226778654974807660082837332750779930122602263919754867989614167115597246996232905193236285063702931364902959408748314362437842372609088453061298334304557606755970889706225747289315557099838976475422773997582004144903521334333362785748673287846567867616359411736075905261515702461619123231146495641417888796369920932842909373443734757086915832775638627026555407934736585339778881756803317407257880339015061520215543999732301517538602473000951531327233714604720577968596954850961391920913629152661085022070048984810762862457471502683807306983094838568693878704828931466315352212924494939921403780550507035556113945764194335430736843775754682205377720639343383576608614052814214281516841487286913728538582712687769424437644382700363600799285598981352079095824803517369716387508335270485764466335675732721503304541999124887854449273463816368357962470904422576257301184827397738333641357208794469932823495125365175760598752229092046592661055327864250278783195915161338699607640785975645641401228295149181426854227234453340337153143060531778998978107097626364444161878072786498934476374642236349976565174732570506232205918171247071060075061341220398375311980225121860495655193626312604517474639491391815932199383668606398581877879591499089246949121769265149938593097518153787161774647486944221777074984605413286780131976636177842286461527127242226973293163416340240838750369089579540652908996112934521770)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15960489665327433090167792834538953687547694968006852694567202658113780036573896617174311175312063064025382,334986145481679182101943687422565689640,196734181878692968323995854476166867241,15960489665327433090167792834538953687547694968006852694570856590798182489719381485665923850490976850258404,51428001000315908326980150339729829528811270241782253816883689,3054513446360062912010184243487921262733802,237829829246228896847712591815975092477014059579625241563412872331814301019944339977586713001306606,1071095853122291690135715379998268066854911321797619341761230503713861209974074838708574717907386394369262293723647]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 490063299935360849311591761558317621937630605079421780424722388006306296361002597428940907628374146356791101958106873112211583314555247070755819711463309866581515845930731619092172242209863238711792579402984781295972759510543140262579013716198387078871300977722261171104922301281474968277215015530246990321201921408675010302919994610034517162890450673276178282846582170928491807402751700166002590243492376799653799418346240047060779892968610928023009205103396079459354780978053071339226874591533208238785575503860867399089509441508689364047927701944327533034515446089150364078616192049415406511858989675734284792920159461563511771761427456360989429221232037833492861900100914490421378973233306348512770862162670214734597176719644366446047639793298780466596513250914746230100562395869318030355022337087107477631011732633214378475914577808127173169484844319184187702714818553919032795942340280312120327350227579936423151514079707412150370622382769564978835268133887991028447373809511673889158058070944146335884715933272837347540311933811414664526223256794934952830942695835001233389165035915096808942329953473228653668466996008950070823908423366496905534586188472474864908360223967342275191255062059877546847768107147207438119859663414612343684302034646302328237465379193371295226550412981993441258181538306722517300073597585964233232154394509722509825569768447797313726573806646440118330658666433115122274103918602575310530708033063324047048210676452732212022989200455396519660939074712046392975571981163793919368149051569443729526008697560204241197054345752200029811933463451232777549141742929496020669574777579235262508008970818000226554450217587380162470532170777687121452970955982362336530695923370969469548671989232911898794565305440666355987169456147353495677823995981509388915745805980254645828869554361421354457967678517220795778453513142044632674003550152114428678988816592175587090721259090023094862990158543619593132339794149850341023416236857632315204690953887273658057355696282788042606962091088225657020675116554866821650268388233824456216508413212332951947408647159166832934048821838316088537435047459160614407167715741068454536626438543469808529339611511347910831325519222735352696155684585736983954505786067895405373278904291563182848382554827071420497416202289956689873270115642209724667075040298916159224505035125815628681064361170044315511300607842712929630909232004874998758508342817842903826243245680158339782539675771615394635939066415156634014346727189833346558424649065886604647667789940407607387945818109448623439762244411821347971796436119357486791464234749034069610768573623947085908565198800523691511622183415786637213422011216952541273298531914033954686094774624630478753583321907817854397635323103252130365556626298634537120311838919644469)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1948301961099540172139623148747430870061974483399274010567285480718803934848485128125714059694904027797,4605853698745472982067619116943666873469136132235033493992402930873406133099771738149126466084352358363540119,68034283009175400756157213694210618858857770604761401023875496130332790684858822452395951209721531753807979203225790294683,1037271317181203338882717655163106432740818997615576097156609985033098398641595595641824527880974069146752372550309,126620033829854377208401626082422302823809059878786620802628948667782921964591330938156254791577027888428460719,1037271372231894278185098098284359600610984875640605997339180186096000823970781354122788238521982022533932277410488,8497327532225501351051599412678236524147232610998104169600300580093443610026631269246194167194174890281559292616223418,4333296167406553421493370907635430304444,15456547098871517616866427421950774475055493156594703794623257078373582752612674739794961019737681162250942,40242836246231324685605844165339840,15456547099038391604047748522137885545849989415548040085432370576025695378223785655871573562708225075292870,22524977802633760055198656181970608526640720583,69610412509539329156385571455355798215380840283876848902833918867080273858227413472096609705001187479977828623218427144921,1508715459144215123764301366166977282436539495999089372,334986226650931677965757479439770069726,36348613544294089948449396315564767,4391782442619921782219608433753717844705,237829841470435504972404187924023511736580861329863744574178654094041489863022276191156511818492642,3510122642071809551966829312399442803246475767751520981813535766979777336841792739663260388,395759938677602437866142388818093255704538687937970706101833374746001518467263496301285,4605882821716234780213093648517100749203306359868999013124876549900283042569959718397256350491184064305933036,93547479535968531620731754838656181510778816047949,37647482419454101843268652326149492386956202163824717059275899140186324437512075607333197454460836460236008150496588121993761622436776,4437086614293694133112160037801,1860308493750484895567150746693480621536692429219662446888143508471809745635879852,82973918217932725814643832554197845901022566242972129430297068596615947633260159732189592545784798253483070434230,297767599320549960002950986585326660543,2618784298013185402962996224014156521935074627485497793971421362761787417760776075270752673529911232727362296032372433065225412595545165376511]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 27522048458933605208699629937081324021064147328808507295578539651296649298304747276909574350897283744401189162054428646595076640598842414383079186768252558688658070705113273808710364288941936895095335635161541900485460994985853450728377628691297550211761039691634826660721271032727610184933027949705568854246773233359619935924627640573125858357555876146567728059303058562521079619376467965631909985113230172856782974947481876407539366352558507044556262122374808192638161985757425372467457200797676250170916281222688369026097658261303245584817294073307305630377163570822751050989805644956797579651095541926107820501810115308718306406231547448745954829161387974911946602631257695018364246108258593881356098580059580033671459616483291043889039725558785499124430947703172771697855734088563699525510667953875236530393147191807741928189807712205899044594876144641888343051934291919308691387845852313161142772950428098810541232493930717245754733622282275020541701171128210012726012069567931775281573339015119751851792422677065737306282282291381389691868595087954306124081828166970176387695728314470304068892376952518053578072178264139019399554822245193377511212137599039306562114713185087684181863384823584503772674193594376612248706435968124620035935712252446227057709121235636724523743374363430840800140408822111862666281849664182806604783583552210789450597649516217021729088262978715400861851877340386963346895647613106227243946305550746307531318205339947235517788977187622219576368002920722137293329521356572724498092642607228946115979200320548253141441428416014299878382947589933517554784408228849891204648757448347381504374834978487176284066100070651301908791065961133043030412111757684811102096175562286189597068958924950769480773951402293061737834729935295705618037176495519967629806829017134277338466240421381639741843989835407549718906907276832907031020675086888382772348970907751374420033111350597752613904439463751757555427650666459009812391727985544813563800289029830412889351546661596178643601839392571640007575205067818748349377661742327005489405261898367262344636139461937213955657401481118506314214207461233855843917513392692867426130420267762526823848636243404665637205620989881604885809466709731794473848098493091804366613408373130373531180938496532668433521364515166265590618972142385333991653877248771793598839748970645866548825842716318995979055904135153254456646735483741152961168371423883394185003466314086059270772724416232342134430454677556180642412197547000325929876634894846274568047640797495570044782076630397340309072607978702205760162552034149732194359335968763773760821543067343660373467303524290830621570633442877372187719970715942487407326489682776516739378465543922605241348889247542754710159082447799946909501386728976832043935477046593863496039822033101879329243525169437395551114442396573078735589270395638)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69691372300930018442830211558504,68633269364746990839343935051582532513837122928493114790912467279139945496564245371633382101365140585,8589247504806682855256206442,68906775915304126959389013505651799391988342581300187140872585417218564020190605743749975429047495788,69691375925493147428529279970414,70273807589775005743527957752707111978046658665639735813625551790317326303268223643265426485370006639,568964071288992006657712889874481461354780217938783667905562492995744267964573700504197664340953532574832,38313243082525767351176026633343068502338673,68632568400288719884317822843820052464499627626979248148790266835120628900680711892272063842646862962,8377999072300869126503640483864752498107864691579890460237726906769918877592613880134692929383539,69453621983529977247137418002672179985631096757834750861509505188157666738178002978248226311833234548,38313239094111395236626066630860337257163893,29089206580057711778770636842799443358140351311898072530724066380768796139346868025431285132408315421359282190480586727074936,1022712923448678992960508882112975985073717974403197388078317572660970896810929843731280538746,8478225339785099128748668579376957734745446114817805416366703978069638590150570076434005919640699,68632568400285735459158034130422970076076193287248545747370926614663161213415838619265252123589324098,570911791224741243513593725497486660,8378031676315956958555108467138484719673320831803834362189981035268445041578752317711774768016711,48984912517074408102215387851367846426619543068603554460406285675375170386292485448,401330861000460227815891404674687440169764617599708214036642532860377626535920564022601,562242375604304359573452783128672157840016821349206248917341163260660655223171041628167135307853451079015,1006608745207068062600576277477103358881341628305648821823139461967624229232046399505583829944204786692242425359800,564775095730434558389133968831703108680269545744350602205547910612338495531175891863678832307536502862156332085540255025966549,6297447378073237554525714667712392415983122215239311007941124094628265662773488745036625989504077351029916447765705569617191010676581276267590267983198073531647303724543]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 717659756988432526124987889324945965499463560553015890628824873767270800673607796803665986309426896200166706960689469674768711894635212181742008160119116722009752734472223350868704691099879080762653308288968479048187422817795292708352300247320025870219952683618226427170776277243711761830448122630292037494699736145884207039608225924943067766775654113243395785933648960655953686377774654363610165273173457442227646993848833344191280285708502545138508803127432624068784582699494770287505335412601253801297750045368314945473180725892042101645801362737655308661466290008098455859283648043519034673977575041764076274692553653295296329709115439416591017981976239633064194608349596322884717916934913430173992093997090846457133211618035349130729974413258536727415753605364766818637256975980023077663101800581672384777640721856868788303399472185048172571724478031512234082549678263665233694837814789859203566930953706591626629455478349829041277595095063727016478255117231399277570861307015039593442214926859074150115101299214429750691442100550259247703091592508748065098451799352484998669732902700251254945987527228739859022084796899040161573261119287204112901646821321214449691256934638672344548691695519719723843864778755295801500631499943366979817870895741166334379789829303107643165621877190482851676389626083498091793964514626948278036717946093417439467261943947134203587066532071459547576463310285589630474505876662006899459930629296707035728233851871566117312591958298466086241249192840990403664383550539644445150562540648219158092657557059757345212717991189244280088354177713373504288620329239058752120290428153696672455748678967575609775490798082453103236383854313944468267736022067059867814256740675766642468294354801086377343611288983468076142292141116009744648463213854666545902380772796857646942975258547750825516406751862591109685931744990223373197675976204865824545839327730230618608593459177828230959255650444655549317403735216687427721556548369268267005845217262258651359541199521108705549950623012970277439109856341424353566975936428412181381301171345284346631213751123455304226204311751089552214955439256230433406168065208897591952633503858060430119291071942313263725378819320074237680462962437386358647154886513112038031040787771034536686505042714176240941987207950871419289704683733788167428361065957515825069793678612099340287027840326117612067939194966405796375976117032454850887354094203545764250034968970288585297900468984704904871923297423321558456675146261509784603777413661294953229834939468671468600291595667428330857987158967071161043823095404302683544579666724716323231823078333381278473583702992695563822913594877252373323274342988511289426127398254777393049401129702726421815383727159585288870183295557498628166571936437213789076813556046239972103352440831533629497498202258937226503086156286259717069357562982097325077012155728832511317267379622225428443102568988876465595653033384)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [68633102490759809518243747940511738017580178387354278432292622455049598384055721525438670320456281650,15456547098370895655322464121389441262672004379734694922195916585417244875779341991565123390826049423126067,14800301888879330509099037733204499551480682600439304235489008303749197645007466808361478764886511235214900,271180036964455537027206124799605354038,15456547098604519237376313661651396761784299142269365729328675482130202551634897274072380950984810901384785,15608849741506482290365654597216539756762261309359996253805569834891233225464036600157473232250694359166557,127867697080233852197892430536025391460278823280923919880282018939560552384521145869685496690576890422332862056,1047492174452152746443336645476709887268865896870030367804508529553784252296959018418011278071164955493459380252267,68632568400288719884317822843820052464501636348574435405903513254188694271215552864738463028114206653,15456547098370895655322464121389441262672004379734694922195916585417244875779341991565123390826049423126462,2532094848802872663812098376685753433071169248425139365814576356128492304076148954587977099035733215491324421995210321855,2532094848802872663812098376685753433071169252948599229836636437455327447701115456207513795570806624586804184180708192192,2532094848802872663812098376685753433071169252948599229836636035622733673720427364444432937512935613326188521919741013953,2532094848802872663812098376685753433071169248425139406242976016853619716125186401446128200772628387738468223709930958786,309093609473006916969250290122772635872945464895646878783780985342137997269587582343768512314471415510865443410784195,309093609473006916969250290122772635872945465447827054421408591465798567902383243331600366720160773941716111396548548,309093609473006916969250290122772635872945465447827054421408591465796375649927246977223061192911699517186627497734085,4605853698745472982067619116943666873469136132235033518524316628949161427275891033102083458756159078626602950,123717140991211430205325074459109536329895762764830103877954686748506834446407259070528218697322405215581876167,15761152383974572976683560672295193967674533203171952422178769093756771072704287544443372901793163643039688,309093609473006916969250290122772635872945465447854019308004574380769493873273350933518719061213345208492432107352009,121294910806419947218908254011289497485769878079062764037549186135552889442153623370630291189496122137137754058,81921771140850048461767150835129019181737828716586594085808520645777873467812572572164217096866372540513753608139,125390718571409524900943027704257072044079178183857065306094480423856871761660153159382512426526995974960820172,83274531668527776401031491659001101527774065577255469890710505300778142886134177297468271942290589124307967913933,83124224958915574403382239939620941684734352952371304374099285477901062401794052203147909897103060532239941087183,123753841448556755705119268708318930857837064047947790845233557969915227140008417187779229755927153769780981714,4605853698746107135817451940862499630097170831767217053887667364217412404407748519416442678290280242791690195,15306484200611514260685019688612967958336174482814335030376405840692242506767374790692648878184744991436756,126198030084238297087705814583839594715100405761333650888127153426244867333547850004308916903321833635852693461,309093609473006916969250290122772635872945464895646878783781647353269964418757151257694667487599614793633401978073046,37731153500122914669097935806002519027459163195269394382785824680860267121456825751968661067349687542222761865175,309093609473006916969250290122772635872945464895646878783781770024751154509635121362756484323091895341963107075469272,37731153500122914669097935806002519027459163262674200979175853450414462799813716903725092039700510322014782861273,1057713141914084214807505422063341535014568083312309605547504549744602659932849863905650256821137871136605545279450,122913740066140247635810765515979040767723756981005271115634390178663971489163376496873468281004921668216401883,562238000335140744881301161736287460140275406766971862059619855215000278967611009740700471570500134481884,1057713031772384468651111665033937082012004867322884312194557757275484642801757933956715897303585130079365212778461,4605853698745472982067619116943666873469136132235033493992402930784170483868872232019025055033860824378748894,309093609473006916969250290122772635872945464895646885366603517320678485015025966197243407183447895873275886823387103,4605853698745472982067619116943666873469136140463159299215802423146296728492885364224253809027617161297899488,2532094848802872663812098376685753433071169252948599229836636437332712836461844390307873902942340054480762720266617991137,2572472061417531556272182596334681270730344699694080817388955737761948489892021811365095128862442447182925875946404818914,37731153500122914669097935806002519027459163262674200979175853462107011149014141761323530308281458323397172899811,8415797557062667192630321893324511034528993799147690387720690599168429314675903740233144565452548563437530570962350053,993532060070341154199347939284878079727882214626307873137506364995531717623141038907637610142752873301402192031718,993532060070341154199347939284878079727882214626307873137506364995531717623141038907637610142752873301402192031719,8497326630183288091520679978578980982184708835247596632871540931804610977999042662743608207098929669315173366938841064,123753438294503163700361368368708428537867002161633324820968250871105418985987344643235270255719941910388912105,4605853698745472982067619116943666873469136132235033518524316628949161427275891033102083458756159078626602986,8304966187643481537616713871513773360940872338194710576010720165294509844494157887893705359400166548899551688366600171,123753438294503163700361368368708430347228851406067221829430878645595313715544849454464647291501252705314254828,1016979909216755105513751883905932979142579943958114056584869788029545232934446630084220952711680299995010579935215,2967419107278430314271948121839390065537008,313496047049560163988129395142515570075506494490907804719774785218071002425179222873567662215915353213910570047740794017585408970284183549,69610411278978205859445364238681691564349666086125513305145169376997867316835486647001741347545606730443306616053842423807]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 84729540369775248429841314410145634091617593278186853207892932889348477642603057840487226309461274722426536520430885101757209005953891159691582223511172103764321194812938954924062668552474170137880654453191901976202394804060324509596555896698724277887403580278828517916595435409519148582407488313422961573505041867380587299993315095105348992240488832091720238041007845370256547914142720330016940988680423576885607510268686664093452827974849670128513950251421880162825766726675330069967792514338767328691802234979472058012561385799748419860700342118605862948763956298945916279834462926100282958027596171530059360601108537378652720931531465823666959082893982433971844982890474040499496835309254402100690949327630774933558936314451107627297263263345385276536603731497884112409812379442644659199296515863949243492331857324037006135534251268121531503919021521171736168810039745931476262084243063111755067435969517895236754567473156489308390146903003042894151729402348857026801174923878237332381741807031059961336604371593622963578050594908867291459863090692950744183818579956002525891943733102026085298774720317186044563234681277248422651003943516539440080878383003868927851676651476920031108749603338484752749669630136876337050434609737525349467440497056022645634401987238603800487572716994772167460894569581865914275964955730528763255469055404927924736347096741063282371197027573269057805378372844331801621795271653159596664836293837670879091124552444627891646249394014944726728968068052994361516216725610471371163893716119202764188626091037123121909443106622859787170795792307362690392545249912720009736667302810225411205151687978036735514187451872152204078205636163147448336894808831447627830493778916354586178029284979464657822883139597753265204393560186801151492872158319459544829715352471580074460290563814917918480277333155189207866131398186092120173773925331339831466307392441469196480053417081436985492393551969894580643528064652562904217207306973446011888761912993110116517351533791225200794680168978330601166851850379983101137626747010695866398765242057254450766793647848365868580001623767761064572224891201986744674802719950603005056947981768303252093150636288298566490597930210492180186089676131524362743743604072609693224783570009011751242369264255411423025142330262451833705522662727899827312965656970180411417746468629139929940074839691748509691876323240671576766935282577319633062143895045582524464550330134688645647073657499847954318766778078205977944713569686575558013262314419077887440952697374999385703440991535600126001381303814588623468287832122635723900212257031188778970709966363180790705938010626618449890351154693277332517838666306748920399258289175459646339146459143956970537476191695807997592060936140991028710549040286735721406627499849648475896823562474051070765504965243638145778341119263857158466927605254131454356321136012410605006832395142252284070414355723716539375192402913462165685449546310423965395254605496863776326773505029668068355261641120211862536972544459339825991415524723141044537250311548241143005079246135693391360705595097276319055783747316500308550243844668)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8377999072300504816789942409638873638812831145032821030313059138300811641024514369697261618835885]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 430 s16 12288 (Replay.Compact.unpack 430 12288 3635166445204645845043109611360631344418063784538382454507001417867206372641834320229955053506286992680901815203929099231033622499109850080828112073614416332540848466045733681648099439781168195018597475755449728761633606578717217396405970749390846683446837391206310941471278025769806816573806255639565107196107609899680173128790862162952977145515719503765433459226007543066604899051729655219452349050117070255137828252627508303870252333892379575909808035856557978228049276628653303509528311488846732665957085818746971739193767053102391193005813082650307749532192790372808939286940438877349622890533494996869232247851082052962131307936303141171213116175104614415960660594156241894626575170723697290965952790431558729758375708158574810779886612775224627970157946814485158043199802680420313826089673432442184161743572328212786062076935871654908111783114322506652151678949140601073204850241158923297223062159103849070045047719851065489238273455122554837926750518443412946147967695321560617402434740124783210981098181249322248053215348724632266039997104794252231214668602203323574724257935052963563915070781837511224083047248798386855387803472003203595212277363001717949058519499313002025448166858807285207358102388631669614792159045847764011160123436984696312591889475720136943592759033892572572458206154320970411984969606955774400154274610388839247633710426730245157808653844062628083114760853796823802746418748022580242989868773025201882001582995831283411973210480230344685043944523831671831067364659020085032221708378658196945355210183687050615009801241677328162610393882164461822081902989901081220904354329996346210394580889711174627141036924616844643976297390078612501490300377475770330978442480208519165753291306332466646846370426667186275617277265190257018008730078400947603943290706042415126339921379242438377319327255098465813892978903591468956664673717657616724691036812245699747450572210463878476850155989564332825516510200222074370553523725883567491868619884881531703227231057187728399587095714791519558307702440889650839552063967755455281244315129020342968213293069829855117075039438071674443001063164346990440839785198833198261544828329833033725003924833841393701284978580647995099792114249040341649709941141260516652641294830850010209339492694516081174647046130125257425159917153744875655774440820434586524298181707655437254455428376632189411837497581892089636334584688083823374612455287283755406221383488724799837139704475282896141580591414711261873544002696403246)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496749476611105469229965610439742686452208985085837960 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12717
  rw [show get s17 12717 = 3618503004345730155203496749476611105469229965610439742686452208985085837960 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496749476611105469229965610439742686452208985085837960)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496749476611105469229965610439742686452208985085837960 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496749476611105469229965610439742686452208985085837960 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=99 ∨ z.val=103 ∨ z.val=120 ∨ z.val=123 ∨ z.val=131 ∨ z.val=141 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=161 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b23,b26,b49,b51,b60,b61,b65,b70,b76,b77,b78,b80,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  have b70 : plus l z d 70 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b23 b26 b49 b51 b60 b61 b65 b70 b76 b77 b78 b80 b86 b90 b102 b113 b125
