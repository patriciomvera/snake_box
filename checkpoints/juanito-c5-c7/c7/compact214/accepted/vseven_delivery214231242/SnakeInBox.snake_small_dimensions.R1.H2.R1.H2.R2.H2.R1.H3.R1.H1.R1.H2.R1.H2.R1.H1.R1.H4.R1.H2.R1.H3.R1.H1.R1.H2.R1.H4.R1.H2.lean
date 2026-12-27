import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 105015642808487)) (leaf 57629541)) (.fork (.fork (leaf 4473289) (leaf 698225385127853240133640929290)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4276503) (leaf 132506789388489)) (leaf 52883652708)) (.fork (.fork (leaf 54860307) (leaf 1158785629363639204299945443412)) (leaf 69826572574823)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 123709890961621)) (leaf 41743278143)) (.fork (.fork (leaf 53002939) (leaf 940910596906454227163330347068)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4407803) (leaf 138005018599603)) (leaf 452771472107)) (.fork (leaf 56171187) (leaf 89620063739907))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel))⟩,(monoC true 27 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 118210990497927)) (leaf 58384685)) (.fork (.fork (leaf 4530727) (leaf 831958574674898568059919335440)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4325697) (leaf 137997233119323)) (leaf 442032743119)) (.fork (.fork (leaf 55597677) (leaf 1242968575382764907675556429942)) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 128108474212521)) (leaf 46574649350)) (.fork (.fork (leaf 54139323) (leaf 1064700371365736244199323451438)) (leaf 67623924883483))) (.fork (.fork (.fork (leaf 4440547) (leaf 140203907735727)) (leaf 464315605771)) (.fork (leaf 56875785) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 113811198713999)) (leaf 58022805)) (.fork (.fork (leaf 4489677) (leaf 767577834835439091427274178582)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4292891) (leaf 134702591025205)) (leaf 435992208065)) (.fork (.fork (leaf 55220799) (leaf 1188499817268455153417691201632)) (leaf 70926621122665)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 124807926014083)) (leaf 43488321625)) (.fork (.fork (leaf 53746059) (leaf 1030033819615609697566438064160)) (leaf 66526426882073))) (.fork (.fork (.fork (leaf 4424169) (leaf 139104664461493)) (leaf 457201197817)) (.fork (leaf 56498907) (leaf 96217938927759))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 123705863954577)) (leaf 58399683)) (.fork (.fork (leaf 4555249) (leaf 911196409186092209084383756336)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4407711) (leaf 138003542139035)) (leaf 448073278175)) (.fork (leaf 55941783) (leaf 85222285795459)))) (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 130306155323469)) (leaf 49796268086)) (.fork (.fork (leaf 54499815) (leaf 1104319288916514748262167855166)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4456895) (leaf 140204578889967)) (leaf 467402990357)) (.fork (leaf 57236277) (leaf 102814740275227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 109411004637315)) (leaf 57826173)) (.fork (.fork (leaf 4489617) (leaf 742796666782183246296282071052)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4276567) (leaf 133606032564323)) (leaf 54494462076)) (.fork (.fork (leaf 55040553) (leaf 1163737994057491022557568221270)) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 124805778268291)) (leaf 42951385169)) (.fork (.fork (leaf 53401953) (leaf 990414902064831194602836918288)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4424109) (leaf 139100905971885)) (leaf 455724622579)) (.fork (leaf 56335047) (leaf 95119231787051))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 120407194820635)) (leaf 58384725)) (.fork (.fork (leaf 4538829) (leaf 841863304062557166928214392852)) (leaf 35736342749209))) (.fork (.fork (.fork (leaf 4366867) (leaf 138001394393243)) (leaf 443509318355)) (.fork (leaf 55777923) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 130303738617901)) (leaf 48051224604)) (.fork (.fork (leaf 54319569) (leaf 1084509830141125496230477217846)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4456865) (leaf 140204578791547)) (leaf 464852542219)) (.fork (leaf 57056031) (leaf 100617059377319))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 114912858316945)) (leaf 58219437)) (.fork (.fork (leaf 4506085) (leaf 792339655980340863884071403552)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4301323) (leaf 135804653068487)) (leaf 440421933773)) (.fork (.fork (leaf 55401045) (leaf 1223161534459014884902752075886)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 125908377247941)) (leaf 45099130993)) (.fork (.fork (leaf 53942691) (leaf 1049843277800734667185862017064)) (leaf 66528306077785))) (.fork (.fork (.fork (leaf 4440475) (leaf 139105067163771)) (leaf 461765157637)) (.fork (leaf 56695539) (leaf 97318390276241))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 123709622493385)) (leaf 39192829977)) (.fork (.fork (leaf 5021748) (leaf 931005867666333557035696324664)) (leaf 48929945346057))) (.fork (.fork (.fork (leaf 4407767) (leaf 138004616012003)) (leaf 451160662759)) (.fork (leaf 56007327) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 132505178579145)) (leaf 51809779796)) (.fork (.fork (leaf 54680061) (leaf 1129071441495734758279226654792)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456945) (leaf 141304358985967)) (leaf 470490374939)) (.fork (leaf 57432909) (leaf 103916265447477))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 107212249784323)) (leaf 57662313)) (.fork (.fork (leaf 4473315) (leaf 727958915513773156287776047110)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4276531) (leaf 133605897822307)) (leaf 53689057392)) (.fork (.fork (leaf 54893079) (leaf 1158785629363652716749034913876)) (leaf 69827243532351)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 124801751244899)) (leaf 42280214599)) (.fork (.fork (leaf 53205321) (leaf 965653078595662189055595044870)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4424097) (leaf 138005152948451)) (leaf 455456154355)) (.fork (leaf 56302275) (leaf 95111044505643))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 119311441764553)) (leaf 58384695)) (.fork (.fork (leaf 4538769) (leaf 841863303177095435342177665044)) (leaf 34636696870935))) (.fork (.fork (.fork (leaf 4342045) (leaf 138001260044443)) (leaf 442301211343)) (.fork (.fork (leaf 55630449) (leaf 1257824460501553204927940493436)) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 129207851573347)) (leaf 47245819920)) (.fork (.fork (leaf 54172095) (leaf 1064700371882249584611865968686)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4440573) (leaf 140204578398331)) (leaf 464584073995)) (.fork (leaf 56908557) (leaf 100615985488007))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 114912724033613)) (leaf 58186665)) (.fork (.fork (leaf 4489713) (leaf 767577834835439091427274276902)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4292929) (leaf 134705544077493)) (leaf 437468783299)) (.fork (.fork (leaf 55253571) (leaf 1198399711211152762293703704676)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 124808731320451)) (leaf 44562194537)) (.fork (.fork (leaf 53778831) (leaf 1049828770395719859609753681960)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4432411) (leaf 139105066770555)) (leaf 461496689413)) (.fork (leaf 56531679) (leaf 96218744414351))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 123709085556937)) (leaf 38521659407)) (.fork (.fork (leaf 4972590) (leaf 931005867408065628105368862776)) (leaf 40133852209157))) (.fork (.fork (.fork (leaf 4407727) (leaf 138004481663099)) (leaf 450892194535)) (.fork (leaf 55974555) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 132503030833321)) (leaf 50601672770)) (.fork (.fork (leaf 54532587) (leaf 1129071441200555326253214793800)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456919) (leaf 141304224686305)) (leaf 467671458581)) (.fork (leaf 57269049) (leaf 103915728511021))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 112711552868493)) (leaf 57990033)) (.fork (.fork (leaf 4489633) (leaf 762606125262424593148619816980)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4276601) (leaf 134702322065461)) (leaf 434381398715)) (.fork (.fork (leaf 55073325) (leaf 1188499817268446144018875940960)) (leaf 70926621089857)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 124806583574659)) (leaf 43219853397)) (.fork (.fork (leaf 53582199) (leaf 1015176725534081272640691126410)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4424161) (leaf 139104127393965)) (leaf 456932729593)) (.fork (leaf 56367819) (leaf 96216999387271))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 122606218076303)) (leaf 58384761)) (.fork (.fork (leaf 4555181) (leaf 846815668756404478836625522758)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4407687) (leaf 138003407790235)) (leaf 443777786579)) (.fork (leaf 55810695) (leaf 85218258542619)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 130303739125805)) (leaf 48453926946)) (.fork (.fork (leaf 54352341) (leaf 1084509830362490931464203583542)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4456879) (leaf 140204578889919)) (leaf 466194883345)) (.fork (leaf 57088803) (leaf 101717107974313))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 117111747322053)) (leaf 58384665)) (.fork (.fork (leaf 4522453) (leaf 792339658304644129070137147424)) (leaf 13745036271621))) (.fork (.fork (.fork (leaf 4309361) (leaf 137997098901595)) (leaf 440690401997)) (.fork (.fork (leaf 55433817) (leaf 1228113899115946189564484649072)) (leaf 72022507954179)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 125909316690019)) (leaf 45636067449)) (.fork (.fork (leaf 53975463) (leaf 1059748007188411278803332268172)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440525) (leaf 140200551768223)) (leaf 463107498759)) (.fork (leaf 56728311) (leaf 98416693764227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,(endC h 11 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 123709890928845)) (leaf 40132468775)) (.fork (.fork (leaf 5218380) (leaf 931005867666333557036501762104)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4407791) (leaf 138005018271867)) (leaf 452503003883)) (.fork (leaf 56138415) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 132506789159081)) (leaf 52212482138)) (.fork (.fork (leaf 54712833) (leaf 1158778375661147563935220793428)) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 4473219) (leaf 688339999733990172990103502854)) (leaf 470758843163)) (.fork (leaf 57465681) (leaf 105014166282395))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 107211444477955)) (leaf 57645927)) (.fork (.fork (leaf 4473301) (leaf 703197093815532109814848192524)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4276519) (leaf 132507057627309)) (leaf 53286355050)) (.fork (.fork (leaf 54876693) (leaf 1158785629363652716749034520660)) (leaf 69827109511271)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 123710025162911)) (leaf 41877512257)) (.fork (.fork (leaf 53188935) (leaf 955748349207967563039883952259)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4424081) (leaf 138005018599635)) (leaf 455321920243)) (.fork (leaf 56187573) (leaf 91818818592899))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 118211393151111)) (leaf 58384693)) (.fork (.fork (leaf 4538755) (leaf 836910939368709852820780105746)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 4334095) (leaf 137997233135739)) (leaf 442166977231)) (.fork (.fork (leaf 55614063) (leaf 1252872095844639916863203786938)) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 129207851311203)) (leaf 46843117578)) (.fork (.fork (leaf 54155709) (leaf 1064700371882249584611597336622)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4440549) (leaf 140204577906811)) (leaf 464449839883)) (.fork (leaf 56892171) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 25 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 114912723574861)) (leaf 58039191)) (.fork (.fork (leaf 4489697) (leaf 767577834835439091427274276886)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4292893) (leaf 134702859460661)) (leaf 437334549187)) (.fork (.fork (leaf 55237185) (leaf 1193447346517305449837751713954)) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 124808194449539)) (leaf 43756789853)) (.fork (.fork (leaf 53762445) (leaf 1030033819615609698666218192928)) (leaf 66526963769369))) (.fork (.fork (.fork (leaf 4424177) (leaf 139105066262651)) (leaf 457335431929)) (.fork (leaf 56515293) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 123709085556881)) (leaf 38118957065)) (.fork (.fork (leaf 4563499) (leaf 911196409186092210184164016176)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407723) (leaf 138004481400955)) (leaf 448207512287)) (.fork (leaf 55958169) (leaf 87420906365063)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 130307497500845)) (leaf 50064736314)) (.fork (.fork (leaf 54516201) (leaf 1129066605497276867736515969096)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4456905) (leaf 140204713140347)) (leaf 467537224469)) (.fork (leaf 57252663) (leaf 102815008776219))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 109412615250051)) (leaf 57842559)) (.fork (.fork (leaf 4489627) (leaf 757673105447744466510940487698)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4276583) (leaf 133606435217507)) (leaf 54628696190)) (.fork (.fork (leaf 55056939) (leaf 1188490447982663666200514658400)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 124806046703747)) (leaf 43085619283)) (.fork (.fork (leaf 53565813) (leaf 990414902064898750246514917392)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424149) (leaf 139103053717709)) (leaf 455858856691)) (.fork (leaf 56351433) (leaf 95119232573485))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 120409073868827)) (leaf 58384753)) (.fork (.fork (leaf 4555177) (leaf 846815667870933741150711365654)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 4407683) (leaf 138001528610971)) (leaf 443643552467)) (.fork (leaf 55794309) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 130303738880045)) (leaf 48185458718)) (.fork (.fork (leaf 54335955) (leaf 1084509830362490931463398277174)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4456873) (leaf 140204578857083)) (leaf 466060649233)) (.fork (leaf 57072417) (leaf 101716973494325))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 116008879808643)) (leaf 58383297)) (.fork (.fork (leaf 4506097) (leaf 792339658304644127970357018656)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4309263) (leaf 137997098901563)) (leaf 440556167885)) (.fork (.fork (leaf 55417431) (leaf 1228109365533442170262822191216)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 125909316427875)) (leaf 45501833335)) (.fork (.fork (leaf 53959077) (leaf 1054795642494563965795006758954)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440493) (leaf 139105067229307)) (leaf 462973264647)) (.fork (leaf 56711925) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 123709622509781)) (leaf 39729766433)) (.fork (.fork (leaf 5021876) (leaf 931005867666333557036501631032)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4407779) (leaf 138004750229731)) (leaf 452368769771)) (.fork (leaf 56122029) (leaf 88521357615247)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 132506252353741)) (leaf 51944013910)) (.fork (.fork (leaf 54696447) (leaf 1138976170883411369896697168012)) (leaf 68727732084829))) (.fork (.fork (.fork (leaf 4465183) (leaf 668530539777937239348428750854)) (leaf 470624609051)) (.fork (leaf 57449295) (leaf 105014032031887))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 107213323526147)) (leaf 57809787)) (.fork (.fork (leaf 4473317) (leaf 737863646672391243276268879882)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4276565) (leaf 133605898084451)) (leaf 53823291506)) (.fork (.fork (leaf 55024167) (leaf 1163730740281207899548793618518)) (leaf 69827243663423)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 124802288115811)) (leaf 42686259806)) (.fork (.fork (leaf 53385567) (leaf 990405230067978467210733617168)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4424105) (leaf 138005287166179)) (leaf 455590388467)) (.fork (leaf 56318661) (leaf 95115071070253))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 120406926319643)) (leaf 58384705)) (.fork (.fork (leaf 4538825) (leaf 841863304062557165278745624596)) (leaf 35736342732825))) (.fork (.fork (.fork (leaf 4358525) (leaf 138001260109979)) (leaf 443375084243)) (.fork (.fork (leaf 55761537) (leaf 2431034422976244434814670925645829369170640906)) (leaf 85216110829595)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 129207986053219)) (leaf 47380054034)) (.fork (.fork (leaf 54303183) (leaf 1084492905179650891422031331382)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4456849) (leaf 140204578660475)) (leaf 464718308107)) (.fork (leaf 56924943) (leaf 100616656707719))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 114912724066449)) (leaf 58203051)) (.fork (.fork (leaf 4497955) (leaf 787387293610796814962434359326)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4292987) (leaf 135804115935383)) (leaf 437603017411)) (.fork (.fork (leaf 55384659) (leaf 1208304440598833875863278780520)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 125907840344261)) (leaf 44964896879)) (.fork (.fork (leaf 53926305) (leaf 1049843277505555235159850156072)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4440451) (leaf 139105067032699)) (leaf 461630923525)) (.fork (leaf 56548065) (leaf 97318389293101))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 123709622460617)) (leaf 39058595863)) (.fork (.fork (leaf 5014110) (leaf 931005867666333555936184696888)) (leaf 47832447000599))) (.fork (.fork (.fork (leaf 4407735) (leaf 138004481728683)) (leaf 451026428647)) (.fork (leaf 55990941) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 132505178579089)) (leaf 51004375112)) (.fork (.fork (leaf 54663675) (leaf 1129071441495703231432567619656)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456929) (leaf 141304358904033)) (leaf 467805692693)) (.fork (leaf 57285435) (leaf 103915996995637))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 112713163448397)) (leaf 58006419)) (.fork (.fork (leaf 4489645) (leaf 767577834835412069279418597398)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4292879) (leaf 134702322573365)) (leaf 435857973953)) (.fork (.fork (leaf 55204413) (leaf 1188499817268455151218130681952)) (leaf 70926621122649)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124807791796355)) (leaf 43354087511)) (.fork (.fork (leaf 53598585) (leaf 1025081454921766890906921844766)) (leaf 66526426865689))) (.fork (.fork (.fork (leaf 4424165) (leaf 139104664330421)) (leaf 457066963705)) (.fork (leaf 56482521) (leaf 96217938911367))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 122606352326811)) (leaf 58384765)) (.fork (.fork (leaf 4555235) (leaf 886434585716887172541300916262)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407707) (leaf 138003407855771)) (leaf 447939044063)) (.fork (leaf 55827081) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 130304007577645)) (leaf 49259331630)) (.fork (.fork (leaf 54483429) (leaf 1084509830362490931464203714614)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4456887) (leaf 140204578889951)) (leaf 466329117457)) (.fork (leaf 57105189) (leaf 102814739554331))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,(endC h 61 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 118209782210711)) (leaf 58384669)) (.fork (.fork (leaf 4522465) (leaf 822024830477183337389646970892)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 4325695) (leaf 137997233119291)) (leaf 441898509007)) (.fork (.fork (leaf 55450203) (leaf 1228113899115955198962762645616)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 127008827564131)) (leaf 46173003905)) (.fork (.fork (leaf 54122937) (leaf 1064685864255900868649226977326)) (leaf 66528440393817))) (.fork (.fork (.fork (leaf 4440533) (leaf 140200551833759)) (leaf 463241732871)) (.fork (leaf 56859399) (leaf 99513654485043))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 123709890961569)) (leaf 41206341687)) (.fork (.fork (leaf 52822711) (leaf 935920755438411884356153589818)) (leaf 53330676293657))) (.fork (.fork (.fork (leaf 4407799) (leaf 138005018534011)) (leaf 452637237995)) (.fork (leaf 56154801) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 132506789388457)) (leaf 52615184480)) (.fork (.fork (leaf 54843921) (leaf 1158785629216065251710269030484)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4473257) (leaf 693292364427837485998026178580)) (leaf 470893077275)) (.fork (leaf 57613155) (leaf 105015642808479))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 105015642808487)) (leaf 57629541)) (.fork (.fork (leaf 4473289) (leaf 698225385127853240133640929290)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4276503) (leaf 132506789388489)) (leaf 52883652708)) (.fork (.fork (leaf 54860307) (leaf 1158785629363639204299945443412)) (leaf 69826572574823)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 123709890961621)) (leaf 41743278143)) (.fork (.fork (leaf 53002939) (leaf 940910596906454227163330347068)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4407803) (leaf 138005018599603)) (leaf 452771472107)) (.fork (leaf 56171187) (leaf 89620063739907))))) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 118210990497927)) (leaf 58384685)) (.fork (.fork (leaf 4530727) (leaf 831958574674898568059919335440)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4325697) (leaf 137997233119323)) (leaf 442032743119)) (.fork (.fork (leaf 55597677) (leaf 1242968575382764907675556429942)) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 128108474212521)) (leaf 46574649350)) (.fork (.fork (leaf 54139323) (leaf 1064700371365736244199323451438)) (leaf 67623924883483))) (.fork (.fork (.fork (leaf 4440547) (leaf 140203907735727)) (leaf 464315605771)) (.fork (leaf 56875785) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 113811198713999)) (leaf 58022805)) (.fork (.fork (leaf 4489677) (leaf 767577834835439091427274178582)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4292891) (leaf 134702591025205)) (leaf 435992208065)) (.fork (.fork (leaf 55220799) (leaf 1188499817268455153417691201632)) (leaf 70926621122665)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 124807926014083)) (leaf 43488321625)) (.fork (.fork (leaf 53746059) (leaf 1030033819615609697566438064160)) (leaf 66526426882073))) (.fork (.fork (.fork (leaf 4424169) (leaf 139104664461493)) (leaf 457201197817)) (.fork (leaf 56498907) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 123705863954577)) (leaf 58399683)) (.fork (.fork (leaf 4555249) (leaf 911196409186092209084383756336)) (leaf 35738356211743))) (.fork (.fork (.fork (leaf 4407711) (leaf 138003542139035)) (leaf 448073278175)) (.fork (leaf 55941783) (leaf 85222285795459)))) (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 130306155323469)) (leaf 49796268086)) (.fork (.fork (leaf 54499815) (leaf 1104319288916514748262167855166)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4456895) (leaf 140204578889967)) (leaf 467402990357)) (.fork (leaf 57236277) (leaf 102814740275227))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 109411004637315)) (leaf 57826173)) (.fork (.fork (leaf 4489617) (leaf 742796666782183246296282071052)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4276567) (leaf 133606032564323)) (leaf 54494462076)) (.fork (.fork (leaf 55040553) (leaf 1163737994057491022557568221270)) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 124805778268291)) (leaf 42951385169)) (.fork (.fork (leaf 53401953) (leaf 990414902064831194602836918288)) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4424109) (leaf 139100905971885)) (leaf 455724622579)) (.fork (leaf 56335047) (leaf 95119231787051))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 120407194820635)) (leaf 58384725)) (.fork (.fork (leaf 4538829) (leaf 841863304062557166928214392852)) (leaf 35736342749209))) (.fork (.fork (.fork (leaf 4366867) (leaf 138001394393243)) (leaf 443509318355)) (.fork (leaf 55777923) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 130303738617901)) (leaf 48051224604)) (.fork (.fork (leaf 54319569) (leaf 1084509830141125496230477217846)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4456865) (leaf 140204578791547)) (leaf 464852542219)) (.fork (leaf 57056031) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 114912858316945)) (leaf 58219437)) (.fork (.fork (leaf 4506085) (leaf 792339655980340863884071403552)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4301323) (leaf 135804653068487)) (leaf 440421933773)) (.fork (.fork (leaf 55401045) (leaf 1223161534459014884902752075886)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 125908377247941)) (leaf 45099130993)) (.fork (.fork (leaf 53942691) (leaf 1049843277800734667185862017064)) (leaf 66528306077785))) (.fork (.fork (.fork (leaf 4440475) (leaf 139105067163771)) (leaf 461765157637)) (.fork (leaf 56695539) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 123709622493385)) (leaf 39192829977)) (.fork (.fork (leaf 5021748) (leaf 931005867666333557035696324664)) (leaf 48929945346057))) (.fork (.fork (.fork (leaf 4407767) (leaf 138004616012003)) (leaf 451160662759)) (.fork (leaf 56007327) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 132505178579145)) (leaf 51809779796)) (.fork (.fork (leaf 54680061) (leaf 1129071441495734758279226654792)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456945) (leaf 141304358985967)) (leaf 470490374939)) (.fork (leaf 57432909) (leaf 103916265447477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 107212249784323)) (leaf 57662313)) (.fork (.fork (leaf 4473315) (leaf 727958915513773156287776047110)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4276531) (leaf 133605897822307)) (leaf 53689057392)) (.fork (.fork (leaf 54893079) (leaf 1158785629363652716749034913876)) (leaf 69827243532351)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 124801751244899)) (leaf 42280214599)) (.fork (.fork (leaf 53205321) (leaf 965653078595662189055595044870)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4424097) (leaf 138005152948451)) (leaf 455456154355)) (.fork (leaf 56302275) (leaf 95111044505643))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 119311441764553)) (leaf 58384695)) (.fork (.fork (leaf 4538769) (leaf 841863303177095435342177665044)) (leaf 34636696870935))) (.fork (.fork (.fork (leaf 4342045) (leaf 138001260044443)) (leaf 442301211343)) (.fork (.fork (leaf 55630449) (leaf 1257824460501553204927940493436)) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 129207851573347)) (leaf 47245819920)) (.fork (.fork (leaf 54172095) (leaf 1064700371882249584611865968686)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4440573) (leaf 140204578398331)) (leaf 464584073995)) (.fork (leaf 56908557) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 114912724033613)) (leaf 58186665)) (.fork (.fork (leaf 4489713) (leaf 767577834835439091427274276902)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4292929) (leaf 134705544077493)) (leaf 437468783299)) (.fork (.fork (leaf 55253571) (leaf 1198399711211152762293703704676)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 124808731320451)) (leaf 44562194537)) (.fork (.fork (leaf 53778831) (leaf 1049828770395719859609753681960)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4432411) (leaf 139105066770555)) (leaf 461496689413)) (.fork (leaf 56531679) (leaf 96218744414351))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 123709085556937)) (leaf 38521659407)) (.fork (.fork (leaf 4972590) (leaf 931005867408065628105368862776)) (leaf 40133852209157))) (.fork (.fork (.fork (leaf 4407727) (leaf 138004481663099)) (leaf 450892194535)) (.fork (leaf 55974555) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 132503030833321)) (leaf 50601672770)) (.fork (.fork (leaf 54532587) (leaf 1129071441200555326253214793800)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456919) (leaf 141304224686305)) (leaf 467671458581)) (.fork (leaf 57269049) (leaf 103915728511021))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 112711552868493)) (leaf 57990033)) (.fork (.fork (leaf 4489633) (leaf 762606125262424593148619816980)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4276601) (leaf 134702322065461)) (leaf 434381398715)) (.fork (.fork (leaf 55073325) (leaf 1188499817268446144018875940960)) (leaf 70926621089857)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 124806583574659)) (leaf 43219853397)) (.fork (.fork (leaf 53582199) (leaf 1015176725534081272640691126410)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4424161) (leaf 139104127393965)) (leaf 456932729593)) (.fork (leaf 56367819) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 122606218076303)) (leaf 58384761)) (.fork (.fork (leaf 4555181) (leaf 846815668756404478836625522758)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4407687) (leaf 138003407790235)) (leaf 443777786579)) (.fork (leaf 55810695) (leaf 85218258542619)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 130303739125805)) (leaf 48453926946)) (.fork (.fork (leaf 54352341) (leaf 1084509830362490931464203583542)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4456879) (leaf 140204578889919)) (leaf 466194883345)) (.fork (leaf 57088803) (leaf 101717107974313)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 117111747322053)) (leaf 58384665)) (.fork (.fork (leaf 4522453) (leaf 792339658304644129070137147424)) (leaf 13745036271621))) (.fork (.fork (.fork (leaf 4309361) (leaf 137997098901595)) (leaf 440690401997)) (.fork (.fork (leaf 55433817) (leaf 1228113899115946189564484649072)) (leaf 72022507954179)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 125909316690019)) (leaf 45636067449)) (.fork (.fork (leaf 53975463) (leaf 1059748007188411278803332268172)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440525) (leaf 140200551768223)) (leaf 463107498759)) (.fork (leaf 56728311) (leaf 98416693764227))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 123709890928845)) (leaf 40132468775)) (.fork (.fork (leaf 5218380) (leaf 931005867666333557036501762104)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4407791) (leaf 138005018271867)) (leaf 452503003883)) (.fork (leaf 56138415) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 132506789159081)) (leaf 52212482138)) (.fork (.fork (leaf 54712833) (leaf 1158778375661147563935220793428)) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 4473219) (leaf 688339999733990172990103502854)) (leaf 470758843163)) (.fork (leaf 57465681) (leaf 105014166282395))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 107211444477955)) (leaf 57645927)) (.fork (.fork (leaf 4473301) (leaf 703197093815532109814848192524)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4276519) (leaf 132507057627309)) (leaf 53286355050)) (.fork (.fork (leaf 54876693) (leaf 1158785629363652716749034520660)) (leaf 69827109511271)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 123710025162911)) (leaf 41877512257)) (.fork (.fork (leaf 53188935) (leaf 955748349207967563039883952259)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4424081) (leaf 138005018599635)) (leaf 455321920243)) (.fork (leaf 56187573) (leaf 91818818592899))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 118211393151111)) (leaf 58384693)) (.fork (.fork (leaf 4538755) (leaf 836910939368709852820780105746)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 4334095) (leaf 137997233135739)) (leaf 442166977231)) (.fork (.fork (leaf 55614063) (leaf 1252872095844639916863203786938)) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 129207851311203)) (leaf 46843117578)) (.fork (.fork (leaf 54155709) (leaf 1064700371882249584611597336622)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4440549) (leaf 140204577906811)) (leaf 464449839883)) (.fork (leaf 56892171) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 114912723574861)) (leaf 58039191)) (.fork (.fork (leaf 4489697) (leaf 767577834835439091427274276886)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4292893) (leaf 134702859460661)) (leaf 437334549187)) (.fork (.fork (leaf 55237185) (leaf 1193447346517305449837751713954)) (leaf 70926889590849)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 124808194449539)) (leaf 43756789853)) (.fork (.fork (leaf 53762445) (leaf 1030033819615609698666218192928)) (leaf 66526963769369))) (.fork (.fork (.fork (leaf 4424177) (leaf 139105066262651)) (leaf 457335431929)) (.fork (leaf 56515293) (leaf 96218610196615))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 123709085556881)) (leaf 38118957065)) (.fork (.fork (leaf 4563499) (leaf 911196409186092210184164016176)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407723) (leaf 138004481400955)) (leaf 448207512287)) (.fork (leaf 55958169) (leaf 87420906365063)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 130307497500845)) (leaf 50064736314)) (.fork (.fork (leaf 54516201) (leaf 1129066605497276867736515969096)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4456905) (leaf 140204713140347)) (leaf 467537224469)) (.fork (leaf 57252663) (leaf 102815008776219))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 109412615250051)) (leaf 57842559)) (.fork (.fork (leaf 4489627) (leaf 757673105447744466510940487698)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4276583) (leaf 133606435217507)) (leaf 54628696190)) (.fork (.fork (leaf 55056939) (leaf 1188490447982663666200514658400)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 124806046703747)) (leaf 43085619283)) (.fork (.fork (leaf 53565813) (leaf 990414902064898750246514917392)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424149) (leaf 139103053717709)) (leaf 455858856691)) (.fork (leaf 56351433) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 120409073868827)) (leaf 58384753)) (.fork (.fork (leaf 4555177) (leaf 846815667870933741150711365654)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 4407683) (leaf 138001528610971)) (leaf 443643552467)) (.fork (leaf 55794309) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 130303738880045)) (leaf 48185458718)) (.fork (.fork (leaf 54335955) (leaf 1084509830362490931463398277174)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4456873) (leaf 140204578857083)) (leaf 466060649233)) (.fork (leaf 57072417) (leaf 101716973494325)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 116008879808643)) (leaf 58383297)) (.fork (.fork (leaf 4506097) (leaf 792339658304644127970357018656)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4309263) (leaf 137997098901563)) (leaf 440556167885)) (.fork (.fork (leaf 55417431) (leaf 1228109365533442170262822191216)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 125909316427875)) (leaf 45501833335)) (.fork (.fork (leaf 53959077) (leaf 1054795642494563965795006758954)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440493) (leaf 139105067229307)) (leaf 462973264647)) (.fork (leaf 56711925) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 123709622509781)) (leaf 39729766433)) (.fork (.fork (leaf 5021876) (leaf 931005867666333557036501631032)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4407779) (leaf 138004750229731)) (leaf 452368769771)) (.fork (leaf 56122029) (leaf 88521357615247)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 132506252353741)) (leaf 51944013910)) (.fork (.fork (leaf 54696447) (leaf 1138976170883411369896697168012)) (leaf 68727732084829))) (.fork (.fork (.fork (leaf 4465183) (leaf 668530539777937239348428750854)) (leaf 470624609051)) (.fork (leaf 57449295) (leaf 105014032031887)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 107213323526147)) (leaf 57809787)) (.fork (.fork (leaf 4473317) (leaf 737863646672391243276268879882)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4276565) (leaf 133605898084451)) (leaf 53823291506)) (.fork (.fork (leaf 55024167) (leaf 1163730740281207899548793618518)) (leaf 69827243663423)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 124802288115811)) (leaf 42686259806)) (.fork (.fork (leaf 53385567) (leaf 990405230067978467210733617168)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4424105) (leaf 138005287166179)) (leaf 455590388467)) (.fork (leaf 56318661) (leaf 95115071070253))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 120406926319643)) (leaf 58384705)) (.fork (.fork (leaf 4538825) (leaf 841863304062557165278745624596)) (leaf 35736342732825))) (.fork (.fork (.fork (leaf 4358525) (leaf 138001260109979)) (leaf 443375084243)) (.fork (.fork (leaf 55761537) (leaf 2431034422976244434814670925645829369170640906)) (leaf 85216110829595)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 129207986053219)) (leaf 47380054034)) (.fork (.fork (leaf 54303183) (leaf 1084492905179650891422031331382)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4456849) (leaf 140204578660475)) (leaf 464718308107)) (.fork (leaf 56924943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 114912724066449)) (leaf 58203051)) (.fork (.fork (leaf 4497955) (leaf 787387293610796814962434359326)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4292987) (leaf 135804115935383)) (leaf 437603017411)) (.fork (.fork (leaf 55384659) (leaf 1208304440598833875863278780520)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 125907840344261)) (leaf 44964896879)) (.fork (.fork (leaf 53926305) (leaf 1049843277505555235159850156072)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4440451) (leaf 139105067032699)) (leaf 461630923525)) (.fork (leaf 56548065) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 123709622460617)) (leaf 39058595863)) (.fork (.fork (leaf 5014110) (leaf 931005867666333555936184696888)) (leaf 47832447000599))) (.fork (.fork (.fork (leaf 4407735) (leaf 138004481728683)) (leaf 451026428647)) (.fork (leaf 55990941) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 132505178579089)) (leaf 51004375112)) (.fork (.fork (leaf 54663675) (leaf 1129071441495703231432567619656)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456929) (leaf 141304358904033)) (leaf 467805692693)) (.fork (leaf 57285435) (leaf 103915996995637))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 112713163448397)) (leaf 58006419)) (.fork (.fork (leaf 4489645) (leaf 767577834835412069279418597398)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4292879) (leaf 134702322573365)) (leaf 435857973953)) (.fork (.fork (leaf 55204413) (leaf 1188499817268455151218130681952)) (leaf 70926621122649)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124807791796355)) (leaf 43354087511)) (.fork (.fork (leaf 53598585) (leaf 1025081454921766890906921844766)) (leaf 66526426865689))) (.fork (.fork (.fork (leaf 4424165) (leaf 139104664330421)) (leaf 457066963705)) (.fork (leaf 56482521) (leaf 96217938911367))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 122606352326811)) (leaf 58384765)) (.fork (.fork (leaf 4555235) (leaf 886434585716887172541300916262)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407707) (leaf 138003407855771)) (leaf 447939044063)) (.fork (leaf 55827081) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 130304007577645)) (leaf 49259331630)) (.fork (.fork (leaf 54483429) (leaf 1084509830362490931464203714614)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4456887) (leaf 140204578889951)) (leaf 466329117457)) (.fork (leaf 57105189) (leaf 102814739554331)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 118209782210711)) (leaf 58384669)) (.fork (.fork (leaf 4522465) (leaf 822024830477183337389646970892)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 4325695) (leaf 137997233119291)) (leaf 441898509007)) (.fork (.fork (leaf 55450203) (leaf 1228113899115955198962762645616)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 127008827564131)) (leaf 46173003905)) (.fork (.fork (leaf 54122937) (leaf 1064685864255900868649226977326)) (leaf 66528440393817))) (.fork (.fork (.fork (leaf 4440533) (leaf 140200551833759)) (leaf 463241732871)) (.fork (leaf 56859399) (leaf 99513654485043))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 123709890961569)) (leaf 41206341687)) (.fork (.fork (leaf 52822711) (leaf 935920755438411884356153589818)) (leaf 53330676293657))) (.fork (.fork (.fork (leaf 4407799) (leaf 138005018534011)) (leaf 452637237995)) (.fork (leaf 56154801) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 132506789388457)) (leaf 52615184480)) (.fork (.fork (leaf 54843921) (leaf 1158785629216065251710269030484)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4473257) (leaf 693292364427837485998026178580)) (leaf 470893077275)) (.fork (leaf 57613155) (leaf 105015642808479))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x15722dcc0010016002400a8003001e001c0098011072e0e6c1ce831d066a005c09a813704c609ac139823302760f842d6814b09ae133426485b9035a0b4c0db82770382072c0ea81db05ce078c13e82f50b520ea4140827504d2118422d845709a20b2c14c826d0b2a067c15082ab019e038c08382c102d6035407d8117031a05cc05780e701d6043c0c282b30a9a05f4137839f02ea0f6c130816d0aae04fc156828d05460a6c0a681490522099420684170aba0f542a445b98002002c001800f072e0e641cd839d04c609ac13985ad029606940cf82c1031a06140be817502da059415285b904fa0ea41348299053a0a840a785b704da0ab415582a302d60a6c0b9814d02f6060c0c582bf033a0b2413a8403080a0984133813f052a051414645b98002002c1cb839907360e74131826b04e60b9c0ea81cb038206dc2dc82750806101420385a904c2099c13681e3027e0b9414681d3028a072414a81bf029a06d40a981ab0542068c155819d02d60afc0b9818b030605ea2dcc0010016003c008839707360c7419a8017026a04dc131826b04e608cc09d83e10b5a052c0a8829f0592067415f818b030605ec0b9816b02c60a8c0aa814f0b6e09b415482ab02d20a840b8815302f20ac40a6818104de05240c483db057a066c16381ab05a206d413b81bf0392074c17281e305ea0a04230845709a2165406780e3020e035407d8117015e039c075810f0a9a155c1cf8261027e0a341488265081a105c2ae83d50a9116de000800b001e004c008839707320c7409a813704c604ec1f0844b077e0f04130854d04ce04fc0578297051a035414880c904ca10341ec855c8b5700040058009002a003c009800500220e5c1cc839b073a0c6418d8017026a009c09b824704c609ac13980430466090c09c813b027a08c4195832f07c2085c189821b062e087c1118227045a08bc2d5828909e6135c26684c905160e54250827d05d2075c0e681c3037206bc2db826d0892101c1df83c104ea09842a682670b4e04fc05783270a060d0419e828d01aa146c28e85b9028a031c1eb837f05920a542aa819d029a0fb415f815304e20a8415b8161030205a40bc81708b6f0004005800f000a00441cb8399073a0c6418d8017026a009c09b824704c609ac1398233048604e409d813d06560cbc1f085ad0296054414f82a902d205c40bc81810b6e09d4201840504c2153413385a7027e02bc193850306820cf414680d50a3614742dc8145018e0f5c1bf81a5052a067c0a682c102a606341508185055605ac0b9817b0566060c13782b904e20fb41f485548b6f0004005800f000a004418c831b002e04d40128027026e091c13582730466090c09c813b027a0cac19783e10596067c160818d030a05f40ba816d055a0a8c2db83270a060d0419e851b0a3a0f5c1bf82410b720b240ce82bf03160adc0c1827105620fb413783e90aaa031c06a80af016e15341d883dd0acd16e60088335002e04d409b823302760f840d682d3036e09dc0e081cb05b2075413c82e7083a133c0f282ef05ee09fc1408435087211842bc859501e603ec07145b78002002c008839707320c7419a8017026a04dc131826b04e608cc09d83e10b5a052c13485a705320a6c1cf82a1029a09841558149027e05ac1468173052205ec1598265030609bc20683d903160afc0ce82c9035a0b4c0db82770382105c0e581d505ce079417b828108c2115c268859501c6041c07d811701ce03ac08785490aae0f542ae45ab8002002c00480150006003c0038013000a0e5c1cc839b073a0c6c19a8447002e04d40198035006e00fc09b824704d609cc119825d027204ec09e832b065e0c842d6814b0946134c1c9849d06f20ddc145850d0a82139c1f1825306e20dd41b9827d04d214042d382e9053202441d7841b078210140eb82a1013209b413a81cd055602140e1816b0a1606e40b9835b02f614ec29e818304a209540c582bf033a0b240d682d3036e09dc0e081cb05b2075413c82e7083a0bbc2be827f01be10d407d80f30af116d6000800b00120054003801307360e74223826b04e6010c1188219042616b40a58151053e12e425d84d909d212d4245846508c6119c25b828704ea09b4140830d055208140b4817102f206040c482bd03360b1c0d581b5037e07240e985af03c60bd40fa81fb04020c2410782150b6209f42d9821f044e16d417b81f70b56084410b8313062e0a24251828a8b6b0004002801106320c6c19a8135004a009c09b824704d609cc0218243027204f4118832b065e16b40a581e505da0b9c0ea81cb038206dc0d682d1059209dc0ce82bf03160adc0c1817b056205cc137816b07b60aac150829904d20c9c281834106e209fc144843506260c44108831706160a2c18183950a3614741a4837f04820a14138847d07d2166c2b280d301aa02d22d9c009002a086c18a83110516128c14445b180120054021849d09420a241458317062116be001800f04d609cc2d6814b03b60b940ea827d03960ea40e08269036e0a640d682a105920aac0ce816b057e05cc0c5818302f516b6000800b072e0e6413181410286051c149814504ce0a341cf813f04c116ae0038013088a111c0fe82ff04060a0c185848b050d16a60038013088a111c22e8465090e0a04141828705ea0c2c0fa820305f9) (ReplayFast.packedGroup 6 0x105c17981f305f608041818309041e08542d9821f044e140c1b8833d051209e4188841d062e0a2c1ca851b06920a14241847d0af6155c06e80fb01d51716000800700260014008831906360cd42228017026a04dc123826b04e608cc09c813b027a0cbc1f085ad0296054414f85b505060aa41568169054605c40bc818103120af40cd82c70b8a060c0c582bf033a0b240d682d3036e09dc0e081cb05b207540ed81e305da07ac17a81f305020bec239846108ae0804184820f042a16cc10f85c105420aac0b58173056609bc1ed85bb052a053414d8269064e140c2df8341067a165413f827901c610d421c80fb01e615e22ddc001001600441cb831d002e04d409b8263028208cc09d83e1028a0a3c1468265027e103420b82610af60f4c06e855701f603aa2e0c001001600441cb831d026a04dc131814102760f842d6814b02a60a640a68269052a0c9c14785bf04ca16542068417020e15ec08b81108b8b0004005800700260014008839706320c6c18e8445002e04d409b824704c609ac0a08233027204f419785ad029616d4141817b056205cc137816b07b60aac1508153053205341348295064e0514147828d04ca04fc2068261079a0f4c1df85c50b8206dc0e081cb05b207540ed81e305da07ac17a81f305020bec1008309041e08542d9821f0a060d0419e827f04f210cc22c85490af6039c07d80dc8b83001c0098011066a117c00b8135026e08cc09d83e10b6a170416880c3021209dc06a8117017603fc2c984610aad1716003801300220c7422f8017026a04dc1238233027a16d423984710b26152405d80d5018516a6000800b000e004c0028011072e0e6c18c831b063a0cd42228017026a009c09b824704c609ac13980430466090c09c813d06560cbc2da8283089e114422e8403080e16a4140826104da078c09f81db051a07540a281cb052a07040a681b702a606b415081a50556067c0b582c102e606340bd8185030605f40c58175057e05b40ce85c5055a068c13482a303560b441938155036a09dc0a781bf052e072416b829103a609940ec840d082e078417582f303e60bec10083030612083c10a85b3043e089c281837106820cf4144827f04f20c4421c83170ae60a2c079839501f6146c06e83490af6120c14245bd8002002c001800f00220e5c1cc839b073a098c13582730b5a052c0a8829f0b7a06940cf82c1031a06140be817502da16ec239828105ea078c2e1826d055205a40b881790302062415e819b0b5e09d4201840504c2099c09f85c5051a09a40a283a9052a09f40a682e502a6074c15081c9055606fc0b581b502e606ac0bd81a30306067415f818a8b5f16bc16381d3035607240df81b48b8700040058003001e0e5c1cc839d04c609ac1398407077e0f0413a826104ce0b2409f819d051a0afc0a2818b052a060c0a6817b02a605cc150816b02c2058c0b482a302e20a6c0bc826903020ea40c4827d057a0b940cd81d3058e07240d581bf036916ee000800b0006003c003801307320e6c1ce826b04e616b40a585bb0a9a099c05780d50186031c2e1827d075209a414c82a10b8a09d416485b7033a06dc15f81c10316072c0c181d502f6076c0b981e302d60bd4155828108b609b22e2c00100160e5c1cd826304d6100c203826104da04fc156828d0546051414d814d0529170e000800b072e0e6c1ce826304d609cc17381d5039607040db85b704ea100c20385a904c209b40f1813f05ca0a340e9814503920a540df814d036a054c0d582a103460aac0ce816b057e05cc0c5818302f516de000800b00260014008839b002e04d409b826b04e608cc09c813b07c20b240ce82bf0316060c0bd817302d6058c1518155029e170413684490b6e0fd41fc85548b8300040058011072e0c7419a801704c609ac1398141046616b40a58151053e0aa41558169054205c40a98179056205340c0826f052a06241ed8145051e0af41468265033604fc20682c704c20b441e68277082e15222ddc0010016000c0078011072e0e6c1ce831d066a005c09a813704c609ac1398233027204ec1f085ad0296054414f83c1080a0e7c136827504c20aa4164813f02d206741468171057e05e40c58181030606240bd82b1057a05cc137819b02d60f6c16382ab03560a840da8153053206fc0a68269039205241d4832703a60a4413e85af04ca0b9c0f1840d03aa0bd40e582d7050207040db82d104ee105c23084570b7e165407180fb01d615642ab83f90b7516fe000800506320c6c1998135026e091c09c813b027a0cbc246849504f20d3c19e85030a52024c04c80868b7b00040058009002a000c0078007002600441cb839b073a0c7419a8445002e04d409b826304d609cc119813902760f842d6814b0b6a0a0c0d682d3036e09dc0e081cb05b207540ed82e703c609f40f582f50b520db424e83a906d607cc1408275051209a417d846108e6116c22b82cb05320804136819f05420c2415582c1041e05ac0c6831102e6061410d82b302fa08a4137817507b605b415682a3053605340a485bd0b2a033c07180d501f602bc075854d0ab2155c1cf83f904c204fc146829104ca103420b85ba8b7b000418d8333026a04dc09c813b091a125429382788b77004418e8017026a04dc119813b07c2038c08380fb022e039c087854907aa)) (q (ReplayFast.packedGroup 4 0x16ac14384c509b613ac25f8487090a1224261827504da0a04154816902e205e40c08189057a066c2d782c703c606ac17a81b503ea06fc17e82030412083c10a85b10b6609f410f82270b7208441058205060a0bfc0fb82f703ca0bb417381d503960b5c0e081b7035a0b441648277033a0afc0c5818302f605cc0b582ab05420a6413483270a06094c1b88341067a0a2413f8279062210d420e8439062e161414580df072a03ec28d80f3069215e423e82848b73002400a80070026111c02182310b560a1c26d84eb042e0c4c18b828909460a2a2d5c0010016002400a8003001e001c009800500220e5c1cc839b073a0c6418d831d066a111400b8135004e04dc123826304d609cc0218233048604e409d813d04620cac19783e10432084c2da8283061a081417f81f703de079c2d582110616080c17e81f503da07940ee81d7039a070c0dc81af0b7216f425884e7097e109c25682670b5209d4165819f058206340c2817d02ea05b42e2826d0892116c1df828104c20bd409f81e3051a076c0a281d5052a072c0a681c102a606dc15081ad02c20b240b4819d02e20afc0bc818b0302060c0c4817b05620af40b9826f033605ac1ed82c702c606ac16882a3036a09dc0aa829b037e053c13481c905ae0a5c19381d30522076413281e1081a) (q (ReplayFast.packedGroup 1 0x540038013000a0e6c1ce831906360cd42228447002e04d40138035026e091c1358273008608cc1218139027a0cac19785ad0296054414f85b50506) (ReplayFast.packedGroup 0 0x800b0012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x2000040002005000040002000090000000020400410042000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040002005000040002000090000000020400410042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xeb400b801d003e009c131826904d605041198239048616b40a58299054209d42d881f30b6609f417381d5039607040db81ad059206740ca818d030a05f40ba816d02ca0a9414e814f0b6a0e7c1df82670a9a09b405782ab055a03540b582a3018603140b9829b05660534137829507b60a3c132840d079a15242a384330476154a2dac00100160024001800f000e004c0028011072e0e6c18d831d066a0e941b28363088a111c00b801d003e04d4013813704c609a413582330472090c09c813b06560c841f085ad02960a6415085af050e098409f828d0b6a0ebc20d83c104da0aac156816b054605cc14d817b056605340c1826f0292062c1ed8291032609940cd840d058e06ac16881b504ee06fc20b81c905ae074c17281e305ea0a04239846708ae118414182fb04020c2410783110436088c286848d06ae165413c80e3023203ec09080e701d203cc08e854b0af2160411d84410aa516d6000800b0012000c007800700260014008839906320c741b28361088a111c00b8135026e0034119813902760c841f085af050e099c2a68297015e042c14880d5022e099406380c901fa10341ec85430892112c231855505060fe417d855d04020c0c241846906120a14107834906221424110821a8b67002400a800700261114223849f008616bc14384e7096a0a2c141831705f60c44100820f061116c6000800b0006003c0038013072e0e641cd83a504c609a413581eb03c6076c0ea81cb038206dc0d682c9033a06540c6818502fa05d40b685b104da116c1df83c10502098413382f3027e078414681d9028a074c14a81c9029a06fc14d81b5054606ac0b182c702d6066c0b9819302f6062c0c145b18002002c00a8003001e00441cb8399063a0cd41d283ad002e098c134826b028208cc2d6814b05320a8415582ad02d60a8c0b9829b02f60acc0a6818304de062c1ed819303360b1c0d582d1036a09dc0df81c903a6076417281e104fa0bcc2588427095a0a04133847308ae0a540a2828f051a099409f840d082e09842bd83cd01ba152407d80e68b5f00040058009002a000c007800700260e6c1ce83a5075a111424d849f04d209ac02185ad02960a6415084db09d612fc24384850912122c144828b04fa09d4136828105060c5c155831102d6083c0b9820902f6080c0c182fd031607d40c982f50336078c16382e50356074c0da81c9037d16b6000800b072e0e6413181410286051c149814504ce0a341cf813f04c116ae0048015000e004c222849b06160c24101820f05fa0c4414184d9051116a60038013088a111c22e8465090e0a04141828705ea0c2c0fa820305f9) (ReplayFast.packedGroup 4 0x5ea2d4c00100160e5c13182610b5204fc0a2828c8b6700040058007002600441ce833508be04d409b813b07c216bc13a8593058e1344168827708ae11842ca45b18002002c0048003001e001c009800500220e6c1ce831b066a0e941b28363088e04d409b826904d604e409d832b06420f842d6814b05320a842d78287075e106c1e0840504da09d415585b102d607cc0b982fb02f608040c183090316083c0c9821503360c54163822303560b4428681b504ee12341ab81bf03920b5c0e9827905ca107426581e30b020bd408e82810242118408c85948b5300040058003001e001c0098399073a0e94134826b04ce153414a810b029a045c14d80fd0546058c0b5817302f6060c0c58193033616a422d8407050209d417a82c703c606ac17281b503a607240df45a98002002c1cd800d04da150c15685a902da078c0ba82e502fa074c0c281c9031a06fc0ca81b5033a06ac0d145b58002002c001800f000e004c1cb839907360e941d6844704c609a41358043046216bc143831304220c2c2da845d0806101420385a905020984133826d03c604fc1468145052a053414d82a3055a05b40ba817d030a06340ca819d034606ac0da81bf0392074c0ec82e503c209f417985b303e516d6000800b0006003c008839707320e6c1ce831d074a)) (q (ReplayFast.packedGroup 2 0x8442d545ad8002002c00480150006003c003801300220e6c1d283ad088a126c24f826904d6010c2d6814b05320a840f681e50b6a0a2427984d909ae1334145828304fa0c5c173821703aa08440e581c1036e16c42a680af0216035408b80cf020a16a41df840304da16cc155819b02d6064c0b9818b0306) (q (ReplayFast.packedGroup 1 0x111c24d849f008608c42d782870b5a07d42d58317051613a4279828305120bf4189820304220c2a2d5c0070026111c2d782870b5a07d40fd8201042e) (ReplayFast.packedGroup 0 0x1200540038013088a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x2000040002005000040002000090000000020800410042000260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040002005000040002000090000000020800410042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xe641cd8319088a111c1f8842b094a12f42598135004e04dc131826704d60a0c143824302720cac19783210b62084418585ad04c204fc1468145052a05340a982a105560ab40b582a302e60a6c0bd826903060ea4193818b04fa064c0cd81a1035206cc0de81c703a20b8c0f082f303e60bec1818285071a0d2428d805700f2018c03f804900d2141c28445ad8002002c00480150006003c0038013000a00441cb839907360e7418e8445088e117c1f884bd0966005c09a8137048e098c133826b05060a1c0a081430526052c0a8829f046604f42d882110616080c17e81f50b6607540e581c1036e06b41df840304da09d415482c902d206740b88195031a06142d6846b08de11cc23882810b260bd405d81e301aa030c2d781d3039206fc0da81ab0b520b1c150819b02a6064c0a6818b052a060c14782b104ca09bc1e685488b5f002400a8003001e001c0098445088e10ac25e84b305060a1c0ec82e503c209f417985af03e6083c17d8309040116b6000800b00120054001800f000e004c008839707320c7419a8445088e0fc421584a90956129425e84b3002e04d409b824704c6099c1358283050e0504119813b027a0f842d882110616080c17e81f50b6607540e581c1036e16b413483a904fa16d4132828f052a05340a982a10b520aac0d582d102d606d413b8173037e0acc0e4826f03a60f6c1e982e503c60bd4140846108ae155c06380eb0256035407d8133016a036c093855f0aba102420985748b6b002400a800f000e004c008833508be12a425584a5097a12cc09a813702760f842d981d5039607040db840d07b2157406480db01aa03ec05a80bb01ce03ac2c985b504ee0b44163819b0326062c0c182b104de0f4c1e6855e8b6b002c008831d002e04d409b823302760f8420b84610a920f0c2ab45ad8002002c001800f072e0e641f8826304ce09ac0a081430526052c14c85ad054205cc0b582aa8b67002400a8003001e001c0098445088e10ac25e84b305060a1c2d882110616080c17e81f503da07940ed82e703c609f40f585af03e6083c17d8309040116c6004801509aa13940218231042e0c4c18b828909460a2a2d7c009002a13542728043093a1284144828b062e0c422d6c00100160054001800f00220e5c1cc831d07e212a425584a5026a04dc131826704d6050409d83e102fa0acc0ba826f02da0f6c1e982ad05460a6c0a68295051e099420683cd0aba157c06480d5016916ae000800b07360e740d182c7033a09d40ca8407031a09b40c282ad02fa05d40b645a98002002c1cd839d077e100c136827505560b1c0b5819b02e6064c0bd818b0305) (ReplayFast.packedGroup 4 0xb3c07380e901e604a413b84170af6152c2b9843f0aa516d6000800b00120054001800f000e004c008839707320e7418e8335088a111c22f83f1095212ac25284e5097a12cc00b8135007204dc131826704d60a0c143823302760f842d882110616080c17e81f50b5a098409f828d028a0a540a68153054205840b4817102f206040c48191033216a4224845b080e0a0413a82f5058a078c2d781d3039206fc0da81ab059e0b1c13b819b0326062c0c1817b056205cc137816b07b6058c1518155029e0a5c1488265081a157406480db01aa03ec05a80bd01d615942af855704ae104423e85988b5300040058009002a000c007800700260014008839707320e6c1ce8319088a111c1f8842b094a12f42598135004e04dc131826704d60a0c143824302720cac19783210b620844185820305fa07d42d68261027e0a340a28295029a054c150816102d205c40bc8181031206440cc848308d211cc14082f503c616bc0e981c9037e06d40d581a3033a06540c6818502fa05d40b685a904da101c13a82c5058e06a40cd81b3032606f40c581c7030607440bd817302d6058c151829b04d20ea4193827d05c6078417981f305f60c0c142838d0692146c02b807900c601fc02480690a0e14222d4c0010016002400a8003001e001c0098005072e)) (q (ReplayFast.packedGroup 3 0x2400a80070026111422384bd09660a0c14385b104220c2c10182fd03ea16ac0d581b5037e07240e982f503c616ba2d5c0010016002400a8003001e001c0098011072e0e641cd839d063a0cd4222844707e212a425284bd0966005c00e8135004e04dc131826704d60a0c14382330472090c09d83e10b620844185820305fa07d42d68261027e0a340a28295029a054c15085a90b6a09b4155816b02e605ec0c1818b0326066c0d081a3058e16ac0ce827505460654227845108a611740aa829b031a0a040a78269030a0bd414b83270566078c148826f0b5e09941ed81d3081a07242ae81bf01b604b40da80fb0266) (q (ReplayFast.packedGroup 2 0xe5c1cc839b073a0cd41f88017026a04dc006826304ce09ac119813902760f842d981d5039607040db81ad0b5a098409f828d028a0a540a68153054216a42da826d055605ac0b985ab05a209dc2d8828108ba118422b82750a860b24055819d01aa065406380cf031a16540c28491056615641ed826e8b63) (ReplayFast.packedGroup 0 0x800b0006003c00380130022))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x2000080002005000040002000090000000020400410042000260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000080002005000040002000090000000020400410042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183ef001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x80000000000000000000000000000000800000000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xbdc0f382ef05020ba4239846703ae0a0c0e682d905fa070c101830503720c2c0d782d304220b2c13b82170626067c230845704360c5c1608227045e0a2c15c84f303060a24158839306f20ddc137851b0a820f6c1a4837506e60a1413f827908f6138424a859b0b2a03e407d80e28b53001c0098445088e010c1188219042616ac143830d040a16bc0fe82ff040616a414145b78002002c001800f000e004c1cb839907360e8c1d383ab088a111c131826904e2010c1188219042616ac143830d040a16cc13985b104da16d413e845d08ca100c20282810506098413382ff027e07dc14682f7028a079414a82e7029a075414d81cb02b6070415581b702d606b40b981a502f6067c0c182c1057116d6000800b00120054001800f000e004c1cb839907360e741d183a7088a111c131826904e2010c2d582870b5e16cc13985b104da12c427384b5084e12b4145828304ce0c5c10b82110616080c17e81f503da07940ee81d7039a070c0dc81af0b6a09d422e84030502098417a813f03c60a340ed814503aa0a540e5814d03820a6c0db815b035a0aac0d2816b033e05cc160817b0572060a2dac0010016000c0078011072e0e6c18e833507460e9c00b826304d209c40a082330b5a052c14c81590b6609cc2d8826d055205a40b8817903020adc15f819d05920b2c0d682d3033e06dc13b82c103820ae40e5818303aa05ec15881db02e609bc0f1816b07b60bd4155828102b611cc22b829b029a0a540a2828f051a099409f840d082e09842bd83cd01ba152407d80e68b6300040058009002a000c007800700260e5c1cc839d07460e9c1d58445088e098c1348271008608c410c82130b560a1c18682050b5e16cc139845b08c6101c1df83c105020a0c13a826104ce0bfc09f81f7051a0bdc0a281e5052a053414d815b02c205a40b8817903020adc15f819d059206b40db81c1039607540ed82e703c609f417a84e703ea0a2c17e83170406085c108830a8b6700040058009002a000c007800700260e5c1cc839b073a0e8c1d58445088e098c1348271008616ac14385af09ca12cc1f8842b05160a0c133827d062e085c108830b04060bf40fa81ed03ca0b9c0ea81cb038206dc0d685b304da116c20383bf050209d413082f5027e078c14682e5028a074c14a81c9029a06fc14d81b502b606ac0b082c702d2066c0b8819302f20adc0c045b38002002c1ce82710b6609d4164819d032a0ae40c1817b0b6205cc0b545b38002002c001800f000e004c1cb83a304c609a4138845d08060a0413082f5027e078c14682e5028a074c14a81c9029a06fc14d81b502b606ac15581a302d606740b9819502f60ae40c145af8002002c00480150006003c0038013000a0e5c1cc839b073a0e8c1d383ab065211142238135004e04dc131826904e2090c09c832b065e16ac143839506fa128c28e82270436085c108830b040616bc13a845d08ca100c202840705020a0c130826704da0bf409f81f5051a0bd40a281e3052a076c0a681d50536072c0ad81c1055606dc0b581ad02e606940bd819f03060ae40ca82c1033a09cc0d1842b035609f40da82e5037e074c0e445af80120054001800f000e004c1d183a707561114223826904e216b40a5829902b2057c0b3816f02ee05fc15a8191033216ac14382c5035206cc0de81c703a216bc14184d9096a12cc233828904fa09cc1408311057a083c0cd8309058e08040d581fb036a07d40df82f50392078c17281d28b5f00040058009002a000c007800700260e641cd83a3074e0eac223826904e216b40a5829902b2057c0b3816f02ee05fc15a85ab050e0bf40fa81ed03ca07740eb81cd038606e40d782cb033e16bc13e84d7084e10ac144826704e60c4415e82c1041e066c15c8309058e060c10081ab02f60bec0da817303e606fc0b581eb0392078c0e981db03b207540f081cb05e6070414081b708b606b413682c9033a16c22d7c0010016002400a8003001e001c009839907360e8c1d3844704d209c42d6814b053205640af816702de05dc0bf82b50b560a1c17182e703c207540e581c1036e06b4164819d032a0ae40c1817b02e605ac2d782670b6209b422d828105ea0bcc0f181f305ca0bec0e9820103920c240df820f036a0c440d58289058e13540cd82bd04e516c6000800b002a000c0078011072e0c7419a83a3074e005c131826904e2050411985ad02960a640ac82a9055605a40ad8171053605e4158814d030209bc14a82b707b605141478193057e0a34132819b04e604fc20682c70956129413082d1079a0f4c13b855f082e02d42a480d5018516be000800b0006003c1cd83a3074e09a413885ad02960a640ac83f1078209cc13682bf05520adc0b4818102f205c22d5c0010016002400a8003001e001c009839b073a0e8c1d383ab088a09a41388043046216b40a5829902b2136c25f84bd090e1214244848b04fa09cc13a826d05020a0c154816902e205e40c082b7057e067416481ad036e07040e581d505ce079417b81f705fe081410585ab0422128c18982888b5b000400583970732098c0a08143028e0a4c0a28267051a0e7c09f82608b57002400a80070026111c02182310432084c105830d04220a1c10b84eb062e0a2a2d4c009002a001c0098447008613a4245828b050e0c5c18582170421) (q (ReplayFast.packedGroup 2 0x441cd839d066a0e8c1d383ab065211142238135004e04dc123826904e2010c1218139027604f4118832b065e0f8410c82130b5a052c14c81590b560a1c18685af0b6609cc2d8826d055205a40b8817903020adc15f819d0b6a09f42db8275059206b40db81c10396075417381e503da07d42d481f703de) (ReplayFast.packedGroup 0 0x2002c00480150006003c0038013000a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x2000004002001000040002000090000000020040400082000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000004002001000040002000090000000020040400082000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xe4c1c6838b0a7e013c03180570a320f5c2d882870b5a11cc233845d08b60a0c13a826d055205a40b88179030206240c88199058a06a40d981bd038e07442da82110616080c17e81f503da079417182e703c207540f481cb03e2070417c81b70b6e0b1c0cd82bd04e616e4107830904020c042dd82fb050a155c0f980ff03d6045c175811504fe11ec2ce45b780020024001800f000e004c002801106360cd419183a707560ca41988445088e0d6c00b801d004204d40138137046608e4121813902760cb419783e10b52144411e85b3072a0e4c29f804f00c6014402b84ff0a320d3c1eb85ad08e606ac16881b504ee06fc230845705ae155c13c80eb092a03ec07185948b6b002400a8043046216cc1ca8393042e0c4c18b828909e60a2a2d6c5b3072a0e4c2d681f70b620a0417b81e50b6916ee2d9838d05f20bec18081f3050a0bcc23f82808b6300040058009002a000c007800700260e6c1ce83a3074e0eac13485af02960a640ac85b3072612fc25e8487090a16c413e827304ea09b40f182e50552074c0b481c902e206fc0bc81b5030206ac0c482c703360af22dac0010016000c007800700260e5c1cc839b07460e9c222844704c609a402182310432084c2d9839507260a1c18685b5089e11542328403080a101c141826104ce09b409f828d028a0a540a6829b02b60aac0b5817302f6060c0c58193033606840d481b3037a071c0e885bb085616ac139820f057e0c240ce820103460bec0d581f3036a0bcc0df81e1039207640e945bb80020024001800f000e004c002801106360c8c1d383ab06520cc4222844706b6005c00e8021026a009c0198137046608e4121813902760cb419783e10b52144411e85b3072a0e4c29f804f00c6014402b84ff0a3209441a783d704fa0b9c17181d503c20bcc0f982fb04020c2410785b904e6153415f80af033a03540d180c7019606ac2aa81b507d612440df857f05ae09e22dac0010016002400a8003001e001c009800500220e6c1ce833506460e8c1d383ab06520cc4222844706b6005c0108135004e04dc13480430466090c09c813b065a0cbc1f085a90a2208f42d7814b053205642d9839507260e3429f804f00c6015c28c83d704ea16d41cf83bf04da0aa40b4817102f206040c4819103320b140d481b3037a071c0e885bb09b213a425a84b305120a2c13e854d04e60c5c17382e3015e0af418881d503c203540cd820f03960bcc06382c7061207040f98557036e07e4168830104ee11f414245bb8002002400a8003001e001c009800500220c6c19183a707560ca41988445088e117c1ad8017003a008409a8027006604dc1198239048604e409d832d065e0f842d48511047a16cc1ca83930a7e013c031805100ae13fc28c8251069e0f5c14185930b7602ec25884af0b56035410780c701960c242aa820107d6124417d858303e609e417982d503c207640e945b58002002c001800f000e004c1cb839907460e9c222826304d216cc1ca839304c204fc14681450b6a099c14a814d0536056c0b0816902e205e40c081890322066416281a9036606f40e381d10b6e0a0c2dd842b0b5609cc10782bd0612066c10082c705f606ac0f981b505e606fc0f081c903b2074a2ddc0090006003c0038013000a004419a8323074e0eac1948331088a111c1ad8017004204d401381370466090c09c813b065a0cbc1f085a90a2208f42d9839507260e3429f804f00c6015c28c83d704fa0b9c17181d503c2072c17981c103e606dc17d82010612083c2dc82730a9a0af4057819b01aa0b1c06381ab05a2155c0da8277037e11f40e4828503a60c1417282fd03c607d417a45b98012005402185b3072a0e4c26a84e505120a2c18b83108b6f002c0048015001e001c009800d096a12cc231854d0a86042c08b80fc8b6b00040058009002a000c007800700260014008839b06360c7419a832307460e9c1d5832906621114223845f06b6005c00e8021026a009c019813704d208cc11c8243027204ec196832f07c216a4288823d0b5e052c14c81590b660e541c9838b0a7e013c031805100ae13fc28c8251069e0f5c1d7841b07e2109c1e0827304fa09b417382a903aa05a40e58171038205e40db8181035a062416482bd033a066c15f82c7031606ac1688183036a09dc0bd81bf02e6072416b816b03a609e415582e5083a056c176829b04fe053421e81490afa0a4406580df0206099406a80fb022e103405d80eb021e164c2aa84b9096e0fe42ae45b3800e0014191832906620d6c09a8027007e04dc12e8243027204ec196832f0b521444289834507be147429e8095013202322d8c009002a001c009800506520cc42228135004e04dc021824302720cb419784db09d61224245828905020a0c17a81f505fa080c104820f0622086c18b822705160e5428e45af8002002c1cb839904c605040a1814705260514133828d073e04fc13045ad801200540038013088e010c0fe82030412083c2d6828709b613ac144828b062e0c422d6c009002a001c0098445008608c410c8213061a0c2c102821105fe0c4c14184d9051116ae00480150086135c273828905160c5c18845a98012000c0078007002600141d383ab06520cc42228447026a009c09b824302720cb4197804d00ee018c03f805700e614741ca83930a7d) (ReplayFast.packedGroup 2 0x10ac2d58273041e0af4184819b04020b1c17d81f303d6078c0ed81d5039616dc0e081b68b53000400580090006003c0038013000a00441cd839d06460e8c1d383ab06520cc4222844706b6005c0108135004e010409b82690466090c09c813b065a0cbc1f085a90a2208f42d7814b053205642d9825f072a)) (q (ReplayFast.packedGroup 1 0xe6c1ce83a3074e0eac222844704d216bc0a5829902b216cc1ca83930b620a1c2d6846708ba116c141827504da0aa40b4817102f206040c485a904fa) (ReplayFast.packedGroup 0 0x10016000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x2000004002005000040002000090000000020080410082000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000004002005000040002000090000000020080410082000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x441cb8399074611142238017026a04dc13182690282050c119813b07da0f8426b84e7097e12d421382870506099c149814b053205640af816702de16cc107830904020bec0f982f303c207640e981c9037e06d40d585b9058e02ec0cd80d5057a031c0c4855503020fa4157826e8b67002400a8005065204d40138137048604e4195832f042a16cc145839506fa128c28e8289044e086c18845b3800600141948135004e04dc021824302720cac1978317062a16cc188822705120e4c28d851d06920c942d445bb8002002c00480150006003c0038013000a0e5c1cc839b07460ca42228447026a009c09b826304d2010c121813904620cac1978219042611942438403080a101c141828704c2099c136830d027e081414682ff028a07dc14a82f7029a079414d815b055605ac0b9817b0306062c2dd819d034606ac0da81bf0392074c0ec81e105e607cc17d82010612083c10a85bd0b7e16c426b84e705160c5c18a85b30622089c14483930a3614741a483250b5116c6001800f000a0eac1948135004e04dc121813906560cbc13e85b105ca0e341a481e30a360bd411381f504360bf410b820304220c2a2dfc009002a00141948135004e00ec09b8247048604e409e832b065e0e541be84a30a3a028411380a304360274188828909ae16c412c835507020d241a585328b7b002400a8003001e0eac021823109aa1394215827d05ca078c17a81f505fa080c1858211042e0c4c18b828909460a2a2ddc009002a000c0078007002600441d3845f002e04d401e803f026e08cc12e813b07da0f840ca82bf031a09cc0c284ab09ca129c159826f07d215542d580c704b6035405b80bf0ace125c2d045b98002002c001800f000e004c1cb839d0746117c131826904ea164c16383bf0336098415e813f03120a340c0814502f20a540b8814d02d20a6c0b0815a8b6f0004005800700260e6c1ce845d08b609d413682c70552066c0b482bd02e206240c081788b6b004419a8135026e04ec1f081ab05a206d413b81bf03920b5c0e9827903b210740f082f3050211cc23084950b2916ce0008005063604d409b813906560cbc190821506220c54144822306f214322d7c0070026111424585af05060bfc0fb45af8002002c0048015001e001c009801107360e7400b8135004a009c09b8233048604ec1f683e1098e13ac2438485091213042d7827504da0a0412082f703ca0b9c0ea81cb038206dc0d682c9033a0afc0c581830b66153405780d901aa03ec06380f10aaa0fa42b845b38002002c001800f00220e5c1d18017026a04dc1318269046604ec1f683e107620e7c130813f051a05140a3814b05320564154816902e20ac413784010aaa15a406380d5016d16a6000800b00120054001800f000e004c002801107320e6c18d83a70652111c22f8017003a04d40128027007a00fc09b823304720974121813902760cac19783ed07c20f8c285804b010a018c04c805100ae025c27f834f0b5214741be82410b5a08142d782870b6615542d580c704b6035405780b7017e159c1d884970b42139c272854c8b6700040058009002a000c007800700260e5c1cc839b073a0e8c1d5844504c609a402183e907ce1124137826104da04fc1468145028e052c14c8159055205a40b882b10306062c2d984e509660fc4215828b0506099c13e8317052a085c0a6821105360c2c0ad820305560bf40b581f502e607b415981e5030a0b9c0c681d5032a072c0ce81c1034606dc0d581ad036a0b240df8275039211740e9828105ca0bd40f145b38002002c00480150006003c003801300220e741d383ab088a005c09a8137001a010c119813b07da0f8413982bf033a068c0d581b5037e07240e985b3050211cc233845d050609d417f82c903ee06b40f781b703ce07040e581d503b6078c0f581f305f616d413e84e7084e0a2c2a183170156085c06a8211018e0c2c2ac830308fe0a122dac011066a005c09a8137046604ec1f683e105d20b9c0eb81e5039a0b640f681c304f207d40dc849508b20bf4169830504ee0a1424085590b2a03ac07d80e28b6700040058009002a000c007800700260e741d58445008616cc14184e9096a1194145827d04ea0c5c1648217035a08440db830b0382080c0e581fd03aa07dc17382f703c916ce000800b00120054001800f07320e8c134804305fe07dc17b81e50b62139c213828b04ce0c5c14a8217029a084414d830b02b6080c15582fd02d607d40b982f50566078c0c281db031a075416081cb033e07040d281b7035916c6000800b0006003c008839d066a0eac00b8135026e08cc09d83ed07c209f417282e703c6075417a81cb03ea070417e81b7060a06b41688285059209dc13a847d080a15642a680c701aa02ba2d7c0010016002400a8003001e001c009839707360e741d183a7075611141318269098e12fc25e8487090a122424585ab04fa09cc13a826d05020a0c1f483e705fe09bc13081f7027e0bdc14681e5028a0b9c0a381d50296072c14c81c102b206dc15481ad02d20b240b8819d05620afc0c581828b5b002400a80070026111c02182310432084c105830d04220a1c10b84eb062e0a2a2d5c011002e04d409b823302760fb41f0856f0aaa02dc06a80c68b530024001800f000e004c1d383ab088a111c1ca83930a7d) (q (ReplayFast.packedGroup 6 0xa122dec0010016002400a8003001e001c009839b073a0e8c1d58445088e09a42df814b053205642de85ad040a16c425584d509ca12f425983f10856129c2d98287050609f410785c30612074c10081c905f606fc0f981b5035616ec22e845b04ea09b42e282a902e205a22ddc00b000e004c22f803d001a172414085bb0b8e096c2d583e70892150c2c98123026604ba2d8c009002a000c007800700260e9c222804304e616c414184e9096a0a2c2d78317042e08422d8c0010016002400a8003001e001c009839b073a0e8c2238269008616fc0a5829902b20bfc0fb81ef03ce16c41458317042e08442d784bf050e16e422e845b0b6e09d413681ab055206d40b481bf02e207242da81d28b730004005839d050216ec2dc82748b5f17242d745b18002002400a8003001e001c009800506360eac1948447026a009c09b8043048604e4118832b065e0c842e484eb09d2139c279828704fa16c4174818103ae06240e682bd0386066c0dc85c1035e06ac0da81bf0392074c17281e30b960a0417a81f505fa080c1858211042e0c4c10d82890446089c1c983790a1a147419285a88b9700040058003001e001c009801107360e7419a83a3002e04d409b8269046604ec1f683e10b7e052c14c815908e6117422d827504da0b2c154819f02d20b040b8818d030a172c2ac855508c20fa413b826f05a60ac41648183033a0afc0c545cb8002002c001800f000a00441cb831d066a0e8c09a813704c609a409c813b07c2031c07580d501f602bc05980b701b6038c2a683b107ba0e7c130813f051a172c1f4826f05620acc0c18173031605ac15f82ab033a056c164829b05a6053413b814908ae1184148859504ca124c206855d0792156a2e5c015026a04dc09d83ed0ad213b42b345c98002002c001800f000e004c0028011072e0e6c18c83a70652111409a8027026e091c1218139027a0cac1978321071a0d241a5851b00ae01e4031807f009201a428483c90a0d16d6000800b00120054001800f00220e5c1cc831d066a0e8c00b8135026e003413182690282010c119813b07da0f841458317042e08442da84d7084e16cc133820f0612080417d81f303d6078c0ed81d5039607040db81ad05a20b2413b819d08c20afc2ac818b018e03fc0c180d5022e05ec15880ab021205cc137854302d60aac0ad829b029a0a541478265081a105c1e685488b6b000c007800507560ca409a8027026e090c09c832b065e09f42d782e5071a0d240f1851b03d6089c0f9831505f60854100820f0611170e00480150006003c1d584d509ca10ac2d9827d041e0b9418481e3040207ac17d81f28b8b002c00a8003001e00441d183a7002e04d409b800d04d208cc09d83ed07c216fc0a5829902b216dc1638273033612ac1f884a7094a064c0c58183056209bc1f48555018e035405580b5016e150c2af83a10acd16f6000800b00120054001800f000e004c002801107320e6c1ce831b066a0e8c1d383ab065211142238017026a009c09b82690466090c09c813b06560cbc19083ed07c216fc0a5829902b2138c1c1839506fa147402b8079012a0284113806300fe0264051821b009601b4046809d042e16f4108820b040a171425584d5097a12cc21584a70b660a1c141827d0a16083c185850d0612080c24682010b860bec0fa81f303da07ac0f281e305ce0b940ea81d3039607240e081bf036e06d42da85c7050211cc22e845b04ea09b416382a9033605a40c98171031605e40c1818105620624137819107d206642aa82c501d60b3c07d827701c6115c23085948b8f00040058003001e001c0098011073a0cd41d1845f002e04d401f813704d208cc12e813b07da0f842df814b053205640af816702de05dc0bf8187031e065c2dd82f304ea078416182e3034e07440d881c7037606f40e281b3039e06a416682e1058a09dc0ef819905e206440f8818905f2060418082af050a09bc23e83e90ab216ac06380d5016e02fc2b384970b411716000800b00120054001800f000e004c1ce83a3074e111422382690b7e052c14c815904e616bc26b84bf096a16cc1438283041e0c2410082fb03e607ac0f181db03aa072c0e081b70b6a16dc14085bb0b7209d22dac011066a005c09a803f026e08cc12e813902760cac1f683e103560b440da8277037e07240e981d903c20bcc140847308ae11842ac80eb01f6038c2ca85b5091a0d3c29d45af8006003c003801300220cd41d58445088e005c09a8137046604ec1f683e104fa16bc143830b040616c40c08189057a066c2e081ab036a06fc0e481d305ca078c0f581f30b8607d40f682f503ca0a04173847308ce075414181cb05f607041008303036e0c2414282d1041e11fc13b85b30ab2115c26880eb0b2a03ec07145c3801200540038013088a07ec17e820105060c2426c85b3041d1706000800b0006003c1ce83a304d216fc0a5829902b216dc16382810b7609d22d8c0010016000c007801107360e8c00b8135026e09a4119813b07da0f842df814b053205640af816702de05e4157817104de05a41f482a90aaa09b406383c101aa02bc2a645bf8002002c1cb839904c605040a1814705260514133828d073e04fc13045bd800a04d401d8137048e04f412c835506920d2c1c085328b7300040058009002a000c00780070026) (ReplayFast.packedGroup 4 0x3c1d5842b0b6609f22e2c0010016000c0078011072e0e641cd831d07460eac1318269028216fc0a5829902b2057c0b3816f0b7a0f641ed826504de0a3c157818103120af4160819b031a06840c281a9056606cc0b981bd02d6071c0b181d102ba0a740a785c504fa109c1338295052e0534148829b051a056c09f82ab04c20efc13645c58002002c0038013073a111417182e503c2074c17981c903e606fc17d81b5050606ac23282c704e916ee0048015000e004c00280110652111c09a8027026e090c09c832b065e16f41eb82090616083c14382150622136c14484a307260a2c28d82270629170e0028011065204d401381370086090c09c832b065e16f41eb821b062e089c14583950a3516ce000800b00120054001800f000e004c008839707320c741d18445088e098c1348141008608c410c82130b7a0f641ed826504de0a3c2e484d5097a12cc1f882870506099c1868295060a053417e829b03ea056c0f6816103ca05a4173817103aa0ac40e581830382062c0db8193035a066c0d081a9036606f40e381d105c607842d8828105e607cc17d83030616084410b8313062e0a24251828a8b6300040058007002600441cd839d0b7a0f6c137845d08b609d413682c9055606740b5819502e606340c282b28b9300442e485bd08ea))) (q (ReplayFast.packedGroup 3 0xe4c28d45c38002002c00480150006003c003801300220e5c1cc831d07460e9c1d5844504c609a40a085bf02960a640ac815f02ce05bc2de83d907b60994137828f055e06040c485c90b86085c10885bb060607ec0fa81ed03ca16cc13982bd033606840d481b3037a071c0e885b704fa12d4213828304ce0bec14a81f3029a07ac14d81e302b6076c0ea81cb038206dc0d681a50b62067c2e282808b6f001c009844505ce0b8c0ea81e1039607040db81ad034a067c2db81f305f60a0c233828105ea078c2e245b78006003c1d182690b7e052c14c815903d60bcc0f1828105ca16dc0e981ab039206fc0da45b38006) (q (ReplayFast.packedGroup 2 0xe9c1d58329088a111c09a8027026e09a40218243027208c4195832f0b7e052c14c815902be059c0b785bd07ae0f6c13782af030206242e485c309c613ac27484e709ca13cc2d68287050609f4139830505fa0af40fa819b03da06840f281a9036606f40e381d10b6e0c0c1858211042e0c4c10d8289044e) (ReplayFast.packedGroup 0 0x120054001800f000e004c00280110746))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x2000008002005000040002000090000000020040410082000260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000008002005000040002000090000000020040410082000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x23047d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x8000000000000000000000000000000080000000000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xe641cd831906360c7419a8447076e0fcc2148017026a009c09b824704c6099c138814102860a4c0a5815102ae08cc1218139027a0cac19785b1074a0ea4193827304fa082410785b502b2054c0a68295028a0a3c1468265027e10341ec8261077e0ecc13682a702ce05bc0bb817f056a0af40cd82c7035606d40df81c903a60b940f185af04220c2c14384db09120a24140831105ee0bd410d81e505da07d410f822705ce0bf4281851b03aa0c141a0833d0692072c16b828504fe070413c8477036e1524168810904ee045c20e843908fa04042bc45af8002000c007800500220c6418d831d0852005c09a8027006a04dc12380430466090c09c813b027a08c4195832f0b620ea4193827d042e0c4c10d8289043e089c26684c90a06146c1298341067a0d242d7828109a216ac0ea82e703ca0bbc0f6827f03ea10c421982fd0a960c140928285026613d423f81310b3916ae008831d066a005c09a8137046604ec1f081cb05ae070413c81b708b20b4413b841708c215242ca80e701f6038a2d7c003001e0c742148017026a04dc119813b0b620ea413e82f705ea079417681f505ce09fc17e81d5086210cc18282d70a960a1413c80e709ea133c07d80e50b4916d6000800b0006003c003801300220e5c1cc839b063a0cd422383b707e610a400b8135026e098c1338271008608cc09d823107c216c41d283a904e609f40af816702de05dc0bf82b5057a066c16385b505020bdc0f282e703aa072c0e081b7035a0b441648277033a0afc15b818102f20abc0b8826f02d20f6c0b082a902b609b40aa844b090a0efc0a7828704c20a5c185813f04220a3418982910512099426684c9081a0f4420b855d0a92036c07d80e68b6b00040058003001e001c009801107360cd422383b707e6005c09a8137001a09c40218233027608c41f085b1074a09cc239848908ba116c143826d06160aa41088169062605c41448179056213440c0826f056e0f6c15f819d05920b4c13b845708c2165406780e301aa03ec05580eb0a860f4c2ab45b18002002c00480150006003c003801300220e5c1cc839d066a111422383b707e610a400b8135026e0034131826704e205040a182930296010c119813b04620f84134829902b216c40b4817102f2060415b8193033616d42d784a1093e09f413985ab057e09d40ce82c9035a06dc0e081cb03aa0b9c0f281ed03ea16dc10285b303ee07bc17b81e705020ba423984670912116c0eb8283050e073417e81c3040606e418581af05a6084416582770626067c22b846105120b0426882b90b2a060c06780e30562035407d826f015603ac1ed854307a6155a2d9c007002611140fe82ff040616cc14145b7801200540038013088e010c11882190426082c1868211050e0c4c26d82888b67002400a80070026111c021823109b2122c14482870626084418545af8002002c0048015000e004c1ce8445088e010c2d685af04060a0c0fe84d909d2122c232846703ee0a24145828704ea0a0418b82f70622079410785b3061207d410081fa8b6b00040058009002a000c0038013000a0e5c1cc839b0636111c09a8137027204ec195832f0642127424d83790a02011c048806301320154042850d07c6142a2d7c0010016000c007800700260e5c1cc839b073a0edc1f9842904c6099c13885ad04060bf40fa81ed03ca16cc13a845d0806101c2d5828104c209b413982f5027e0eb40f1828d04fa0514172829503a605340e4829b037e056c0da82ab035605ac0d18173033a05ec0ca82b9030516ce000800b0006003c003801300220e5c1cc839b063a0cd41db83f30852005c09a813704c6099c1388141046604ec1f082c7035606d40df81c903a616cc0f181eb05ea07cc140845b0b5e09b413983ad04fa0b9c0ea81cb038206dc0d682d1059209dc0ce8461032a0ae40c1817b056205cc137816b07b60aac0ad829b029a0a540a2828f051a099409f840d07a2105c130854907a604242ab811701fd16b610485ad041d16ce001800f07e610a40ed82e503aa09f40e583ad038209cc0db82bf035a0b240ce45b18002002c001800f072e0e641cd83b704c6099c0b082a902b609b414d83bf029a098414a813f028a0a322d7c0010016000c0078007002600441cb839907360c7419a8445088e0edc00b8135026e098c1338271028208cc09d83e108ce122422d8283050e09b417d82a9040205a41848171041e05e42d6818104060adc17e82bf03ea06740f682c903ca07740eb81cd038606e40d782d3059609dc0cf846105820ae40c1817b056205cc137816b07b60aac0ad829b029a0a540a2828f051a099409f840d07a2105c130854907a604242ab811701fd16b60048015000e004c2238043046216b4144831106260c5c108828b061613ac14345ad801200540038013088e010c27984db05160a1c18b830b042e08422d5c0010016002400a8003001e001c009839707320e6c2228447076e10a4131826704e2010c11882190426117423284870806101c1408283050e0984136830d027e081414685a9028a079414a814d0536056c155816b02e605ec0c182b90582067c0d281ad036e07040e581d503b60b9c0f1827d05ea127425081f505fa080c1858211042e0c4c18b828909e60a2a2d4c0070026111422e846505020a0c17b82ff03ed) (ReplayFast.packedGroup 4 0xafc0db819d035a0b222d5c0010016000c007800700260e6c1f9842904e216c41d283a904e609f40f682f503ca0a04173845b03aa09b40e582a9038205a40db8171035a05e41648181033a0afc15b45bb8002002c001800f000e004c0088397073a0c7419a844507e610a400b8135026e098c1388141046604ec1f085b1074a0ea4139827d0b72059c0b7817702fe0ad415e819b028a0a3c1468265027e10341ec826108060ecc13a82cb058e067c0d582c1036a0ae40df81830392074c17281e30b760a0423382830b56080c17e81f503da079417381d5039607040db81ad05a20b2413b819d082e118415f8549056e04240c08117055e03fc13783d30aad16ae2d683950b5516ee001800f000e004c008831d066a11141f98429002e04d409b8271046604e409d83e10b620e941d4827304fa16e40b3816f05ee0bd40f281f505ce07540e581c1036e06b416882c904ee067420b82bf0a920adc0738109030203ec08b82af01b603fc13783d30aaa0fe42dd828305fa080c2d683950b5516ee00a8013002204d409b813b07c212e425b855c8b7300040058003001e0e5c1cc839b076e098c133814102860a4c0a5815102ae057c153815904da054c1df814d04c20a5409f8145051916ae000800b00120054001800f000e004c0028011072e)) (q (ReplayFast.packedGroup 3 0x5642dc827508ba11942438403080e16a41408283050e098413681e5027e0aa4173828d02d207540b881cb02f207040c081b7056e06b415f81a5033a067c0d182c103560ae40da8183037e05ec15881c902e609bc0e9816b07b60b9415581e302b60bd40aa81f5029e0bf414b8203052216b41858265072a084420683d10b5d16e6000800b0006003c0038013073611141f9842904e216c41d283a904e609f42dc816702de05dc0bf82b5057a066c16582c7033e06ac16081b5057206fc0c181c90b6a074c10182e503c616ac0fa82fd0506118c233826d05020aa417b816903ca05c4173817903aa06040e582b70382) (q (ReplayFast.packedGroup 2 0x1418c831b026a04dc1238139027a0cbc2d883270b6e134c1c9837906ee0dc42a08503014e02a405245b78002002c001800f000e004c008839707320e6c1ce831d088a111c1db83f30852098c13382710b620e941d4827304fa16dc10285b303ee07bc0f382e903ae07340e181b9035e16ec14a814d02a6) (ReplayFast.packedGroup 0 0x8009002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x2000004002009000040002000090000000020040410042000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000004002009000040002000090000000020040410042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x10c2e3828309b213a4245846705120a2c1438281062e0bcc18881f3041e07e41848201060207ec14281f505ea078c0ed81d5039607040db81ad05a209dc23e85c88b9700040058009002a000c0038005072e0e641ad8135004e00fc09b825d048604e4196832f072a0dfc2508501008e0194031807f00ae017c03b851d0a220cec1a285388b8f000400580090006003c0028011073a0c641998335085204d4015803b026e091c139813d0b6208442dd820305fa07d40f681e503ba075c2e185c7038206dc0d682d104ee16cc14082f505e6078c0f982e505f609f4100830306da0da42e4838d04b20d541a4834b0b9609d4164819d057e062c0c182b104de0f6c2dc82490a62147c03d807f00dd172e0038013088e0d6c09a8033007e04dc12e8139065a121c2da828704a20c2429c820f045a16ba2e4c0010016004c008839d066a005c0108135026e08cc09d83e1050a11d423c85b904ea113c22885bd0aea08f40938557026604aa2dcc0010016000c007801300220e5c1cc839b063a0edc00b8135026e098c1338273046604ec1f082c9033a0afc0c5818302f60ac40b9826f02d6058c2dc815d04da0a7422483bf029e155c130829701fe04fc08b828d02120a44132840d07a215222d9c0010016001c009839b073a09cc22e845b04ea09b4164819d057e062c0c1817b0b7205cc0b545c78002001c00980110636111c1ad801d026a00fc09b823904ba04e409d832d039607540ed81e305da07ac17a81f305020bec239848904020c0c1438309041e16bc10e8225044e08b42db82850b8e13fc19f85b3068a1444287838907be14ea2d9c35b026a00fc020813704ba04e419685390a6a097c1ab85b28b8f010c1a9834f04fe16cc27b84f505160a2418b83108b6f00141ad8135004e00fc09b825d048604e4196832f071a0d541a4851b067614e22e1c00700260014223835b026a009c01b803f026e09741218139065a0cbc12a85c3036e07040e581d503b6078c0f582f503e60a0417d848908fe08041818287050a0c241c68349041e16bc113822d0a360cec29c45c38002002c0038013000a0e74223835b026a009c01f813704ba090c09c832d065e170c2df8287071a0d2424382750b6e089c116851b067614e22e2c0010016000c007839707320e6c1ce83b704c6099c13981a3058e067413a82bf0806101c0c5826104da060c09f817b051a05cc0a2816b052a0aac0a6815b0535170e002833506b604d4013803f026e09741218139065a0cbc0d582d10b7e06d413b838d069206fc23081c90502074c0ec81e105e607cc17d82010612083c2d78227045a146c19d85388b8300040058003001e0e5c1cc839b076e098c13381610552056c136829b077e05341308295027e051414645bf866a06ac16881b504ee06fc230847d03920a0414281d30606076417d81e103e60bca2ddc009002a001c009844700860824185820f050e136c275828905160c5c18845bd8002002c00480150006003c0038013072e0e641cd8335088a111c1ad83b7085204d409b826304ce09cc021813904620cb410c8213089e114422e8465090e100c203828105060a1c130826d061a04fc102828d05fe05140fb829505ee05340f2829b02b60aac0b5817302f6060c0c582bf033a068c0d581b5037e07240e981d903c20bcc0f982fb0b7a07540e581c1036e0b442dd827708fa0a14181830506160bf410881f5042e0bd410d81e3044a0b94288827d06fe12742d845bd80120054001800f0852076c17381e304fa16a424e84a10b6208422ddc0010016000c007801107320c7419a83b7002e099c1398233035a0b440d28277033e0b040c6818502fa0acc0ba826f02da0ab40ae829d029e0a5c1488265081a105c1e885490aea042408b81008b7300040058003001e00441cb8399063a0cd41db8017026a04dc131826704e60504119813b07c20aa4155816902b605c414d8179056205340c0826f052a06241ed8145051e0af41468265033604fc20683d1058e098416883d304ee155c20b80ff0a92045c08445b78002002c0048015000e004c1cd827309b613ac242848905120a2c1368281062a0aa41878169041a05c410381790402060417d818903e60af4179819b03c20b1c0ec81ab03a606d40e481be8b6b00040058003001e004c008839707320e6c18e8335076e005c131826704e608cc22784510806101c2d4826104da078c09f81db051a07540a281cb052a07040a681b7053606b40ad81a50556067c0b582c102e606340bd8185030605f4159818b02ea09bc15f816d07b6067415681a302ba0b4414e8277029e0a5c1488265081a105c1e885490ae6042408b81008b67004409a813702760f840e582d903aa09e40ed8459092a078c17681eb04fe07cc17d8303050a11d423f847b0b2a167407180fb01f116c60048015008608c410b8313062e0a24279828a8b5f086c0048015042a0c4418a828909e60a2a2d6c0010016002400a800700260e6c1ce844704e61364274848b08ca118c233828905160a1c13a826d05020c54154830f02d208340b8830702f207fc0c081f9031207cc15e82f30336078416381d90356074c0da81c9037d16ae0038013088a111c0fe82ff04060a0c185848b050d16a60038013088a111c22e8465090e0a04141828705ea0c2c0fa820305f9) (q (ReplayFast.packedGroup 6 0x16d41438425061209e41078525045216ba2e9c0010016002400a8007002600441ce8335088e010c26c84e909161194233828905160a1c13a8281062e0bcc18881f3041e07e41848201060207ec14281f508ea0bd40f181db03aa072c0e081b7035a0b442dc847904ed170e0048015000e004c19a8445088e010c2e1828309b213a4245846705120a2c1438281062e0bcc18881f3041e07e41848201060207ec14281f508fa0bd413b81e305a2076c0db81d5039607022e1c2fd03ea170a2e6c00100160024001800f000e004c0028011072e0e641cd839d06320c6c18e8335088a111c1db8429026a04dc123826304ce09cc0a081430526052c0a88157027204f419783a9064e09f429f82e7009e075403181cb00a6070428181b706820cf42e6815902a6053414a8145051e0a34132813f081a0f6413083bf08060ecc1368275054e059c0b7817702fe061c15d8199058a06a40d981bd038e074417181e10ba6175414185b70502118423f8277050a0b3c18181b505f606fc0f981c903d6074c0f182e48bab002400a800700260cd4223804309b213a4245846705120a2c1438281062e0bcc18881f3041e07e41848201060207ec14281f508fa0bd413b81e3059e0b940da81d3039206fa2e9c009002a001c0098445088e010c2d481eb03e6174414184d909d2122c233828905160a1c140831705ea0c440fa820f03f60c2410045d1800e004c0028011063a005c09a8137046604e409d83e105fa0bec0fa830305ea0a14140848308ee119c2a480c301ce042406a80fb022e02cc06d80ff0aae15641e983f90aba0f242ad45a9863a0cd400b823303c60bac172827f03a610cc0e482d50a9206fc13c8109036a045c167810104ee10e420e85788b9b001c009844504e6057c0b3816f02ee05fc0c382bb033216fc14085cd035206cc0de81c703a20b8c0f082f303e607e42d485d105060bf40fa82f503c60b940e981c9037e06d40d581a3033a0afc0c5818302f616b40b9816a8ba300040058009002a001c009839b073a111c139804309b213a4245846508c60a24145828704ea09b418b82a9062205a41078171061205e4100818103f606240fa82bd05ea066c0f182c705ca06ac0e981b5039206fa2d4c0010016002400a800700260e6c1ce8335088a111c13980430b5209d42db828309b213a4245846305120a2c143826d062e0aa41888169041e05c4184817906020604142818908fa0af413b819b05a20b1a2dbc2fd0b6e07d40da82f5037e078c0e482e503a516a60038013088a11942d4828303c616dc17281b503a607240df45cd8002002c1cd839d04e60684162819b04ea0af4203818904da0604154817902e205a22dbc33503520b3c0d98277037a11f40e3828503a20c0c17182fb03c207cc17945ad8002002c001800f002600441cb839907360e7418e8335076e005c131826704e608cc2d68275089e1144201840704c209b409f82a905560a340b4815b02e205540bc82b1029e0604137829703120f6c14882bd04ca066c20683d103420b3c13b84170a9215d40848117020116b6000800b002600441cd8335002e04d409b8273046604ec1f082c5058e06a4167819b036609dc15e81bd0312071c16a818103a209e40bc82af05c610740b8826f05d605a41ed827f055210e421a826d0af211240938557026604aa2dfc0010016001c009801107360e7419a8445002e04d409b8273046604ec1f0847308ce117422d828304ea09b4154816902e205e40c08189057a066c16381ab05a216fc0da8277037e115c0e482d703a609e4172849505da165413f80e3087210d407d80f30af1171e0038013088a07b417b81f505020bf423382828b7b00040048015000a0c6418d8135026e091c09c813d065e134c1c9837906ee0dc42a08503014e02a405245c98012001c0098005088a111c1ad8135004e00fc09b825d048604e4196832f071a0d541a4851b00ae02540318099009e023429f83790a79172e000800b0006003c0038013072e0e6422283b704c6099c139814102860a4c0a58269053205642e0816902e205e40c08189057a066c2e281ab036a06fc0e481d303b207842e585cf040a17241c683550b7a171c14185ad044e08b42db45bd8002002c004801500060e5c1cc835b026a00fc09b825d02720cb424e83790a0214f4023806300bd1726000800b00120054001800f000e004c0028011072e0e641ce844506b610a409a8027006600d401b803f026e091c12e8243027204ec09e832d065e0f842e484d3072612741bc837704fa1404172804703c6018c02b805f00c214f429d854104aa0d141a9825106760d441a782530a360f5c2de82750b9a0a0c17f81f703de079c17481d70ba206dc0e081cb05b2075416f827905ce09ec0f282ef03da0bdc13f81f50502110c17e84730912125422c83050b2a0a1406780e308f6035407d80c101ee03e42d1859109f2166a2e8c335035a0b442d985b904ee0a0421a82f705da09fa2e7c009002a001c0098447008608c410c821304160c341088287042e13ac18b828a8b9b002400a80070026111c02182310432084c274848b08ce0a2c1438281062e0c3417a8217040a07d410885ab03f60c2c0fb830305ee0a140f282ed05ce09fc0ea847b039607040db81ad0b7117260048015000e004c19a8445088e) (ReplayFast.packedGroup 5 0x28135004e00ec09b8247048604e409e832d065e172c2e7838d04b20d541a4834b0b920e0428d85330142028c04e45cf8002002c00480150006003c002839707320c6418d835b085204d40138037007e04dc123825d048604e409d813d065a0cbc2e585cf072a0dfc250851d04fa015c03c8095044e018c03f80990436011c0268067011a085c28082110a06082c1a0833d040a16ac0fb85b3040616f40fa85c704aa14f429c83df0672144a2e3c0010016000c0078007002600441cb839907360e7418e8445076e098c13382730282050c149814b02a2055c2e3815902a6053414a8145051e0a34132813f081a0f6413083bf08060ecc1368275054e059c0b7817702fe061c15d8199058a06a40d981bd038e074417185a903d60bd40f982810ba2119c14145c784e6057c2e38167050205bc17a817703c605fc172818703a60aec0e48199037e06d40d581a3033a0afc0c5818302f616b40b9816a8b7b002400a80070026111422385bd03f60bf4100828309b2122c14482870622083c18445b3801200540038013088e16f4104830b041e0a1c18884db0511172e18f83270b95171e000800506320c6c09a8027026e091c1218139027a0cb419782030b8e079417381d5039607040db85b304d20c9c28e807900fe019c2818341067a16fa2e7c5bd0b9e08142d845bd8002002c004801500060e5c1cc835b026a00fc09b825d02720cb41c9849d06f216f42e585010672011c29d806300bd16f619385bc8b6316c410885ab0b7607dc10185c703ca07740eb81cd0b9a070c0dc45c9800a0d6c09a8027007e04dc12e824302720cb4197838d06aa0d242e485cb063e0ce428d8539012a026404645c98006003c1d483270b911736000800b0012000c0078007002600441cb8399073a0cd42228447076e10a400b8135026e0034131826704e605040a18293029608cc09d83e10b9a09a42e58299066e0ce40ac85c102d205c40bc818103120af40cd85c5035606d40df81c903a607640f085c30ba60a0c17e81f50b720a04239848908ba116c14382750b6606dc0e081cb05b2075416f81db05ce09ec0f1827d03d60db41b581f305f608041818309050a083c23a85af045216d413c849508b2165406780e301aa03ec05580eb01e6150c2ab83d3081609bc158818303160afc0ce82c905a609dc21285768b6b000418d8333005e093429245b3835a16ca2dcc00100160024001800f000e004c008839d06360ccc19a844708520bcc17a81f303c60bec0ed82e504020c0c0ea82dd04fa0a140e582d704f60db41b58475038206dc0d682d104ee11e42dc8275090e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x2000044002009000040002000090000000020480410042000260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000044002009000040002000090000000020480410042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4dc12e8139065a0c842d483390a1a0154036806300fe013403e8515068a14d22e1c00100120054001800f000e004c002801106360eb41b2836706c6111424d849f085204d40138041026e09f4021824302720cb419085a9066e0c7c14082f303e607e42e08283097212ec26c84e90b5e0a241458223044e0c5c286851d0a320c441ab825f071a0e2c1eb820f0612080418081fb050a07d417a81e305d60b9413f81d305b611ec16a827b0b3e09e421d84430236163c090811e8b83002400a849b093e010c17e82fb03ea08042d8830909b213a4107828905160c5c18845b98012005424d849f008608c410b8313062e0a24279828a8b7f000400480150006003c0038013000a0c6c1d6836506ce0d8c24d849f0852006c09a8027008204dc13e8043048604e419683210b520cdc18f8237098e136c275848909860a241458281062e0bcc18881f3041e0bec10482010606080c10382fd041a07d418782f5062a078c1758223044e0b94286851d03a60b6c1ab825f071a0e2c16a827b050a09fc13c843b088611ec21e858d0b12033406a80b88b5300040058009002a000c0078007002600141cb839907360e7418d83a5075a0d941b38363088a0d6c24d849f076e10a400f8135026e098c133826904fa05040a1829302960a640ac813902760cb41908513009a0894031821b00a2015402b805f042e1434108848d06ae082c10285a9067e08ec19d85ad03ee16bc14185bd04ea16fc1df826d055205a40b88179030206240c88199058a06a40d981bd038e074417181e10b76136c275848905120a2c140831505e60c3c0f9820d05f6081c10045bb8006003c0038013075a111c214827d050e0c2c10182fd03ea07b40f282e703aa072c0e081b7035a16ea2dfc0010016000c0078007002600441cb8399066a0e941d68447076e10a409a8137001a098c133826904fa04ec1f08261027e0a340a28295029a0a6c0ad816102d205c40bc8181031206440cc82c50b7e11cc244845b050e150c18580ab040616e406a82fd019e07d42ca81ed08ae11640f2827704f20b9c16781d5036a0b5c0df45bf8006003c0038013075a111c214827d05020bdc0f282e703aa072c0e081b7035a0b240ce8195031a06140be817502da16cc24282870b620c2c0fa820305f916ce000800b0006003c1cc839b074a0edc133826904da16cc156829702ba0a740a745bd8002002c001800f002600441cb839907360c7419a83a5075a0edc214801704c6099c134827d0466113c22a8403080e16ac130826d03c604fc172828d03a605140e48295037e05340da829b0356056c0d182ab033a05ac0ca8173031a05ec0c2818302fa0acc0c5817504de064c0b683db03360ab40d0815d03520b3c14e81b304ee053c0de8297038e0b5414881d104f20994171840d07a20bac2a3827f01ce10e421e80fb01be16122ddc00100160024001800f000e004c008839707320e6c1ce831d074a0d841db8017026a04dc131826704d205040a1829302960a640ac8233027204ec1f08275059206740ca818d030a05f40ba816d0b6211cc22d826d05520ab40b4815d02e20a740bc814f03020a5c0c4819103320b142d985b50b6e05cc0b582ab02b60a6c0a68295051e099420683d90a8e030c073810901aa03ec08b80b301b603fc2dc85570ab20f4c1fc855b0ab916e6001800f066a0eb41ad8429026a00dc01f813704fa097409c832d04aa11fc230853904ee0e341678285036a0c0c0df82fb039207cc0e981eb03c60b922dbc011066a005c09a8137046604ec1f0817b0566060c137818b07b60f4c0c9819b058e0b4413b846108ae155c2ca80eb01f6038a2dac0010016000c007839707320c741d283b704c6099c134814107660f3c132826f051e0acc14a8173029a05ac14d82ab02b516ce000800b0006003c008839707320c741d283b7002e0034131826704d208cc1308543027e02ac14680d5028a0a44061829504ca053420683d90536151c0ad83d1055609bc0b582b302e516c6000800b002a000c007801300220e5c1cc831d074a0eb41db8429002e04d409b826304ce09a413e8233027204ec1f0828105ea078c17281d3039206fc0da81ab058e066c0c9818b030605ec0b9816b02c6057414e814f052e16c4224844b077e098409f828d028a0a4414a8265029a10341ec829b02b605840b48171056209bc1e885470186039c08480d501f6045c05a80c101b603fc2af855509ba0fe42d184cd0ab916c6000800b0006003c003801300220e5c1cc839b063a0e9422f83b7002e0034131826704d205040a1829302960a640ac823304da164c15482ab017604bc0b4815b01aa04cc0b8829b0186048c158814d0a8609bc14a83cf07b60a3c132840d0a8d16be000800b00120054001800f000e004c1cb839907360e741d283ad088e126c24f83b70852098c133826904fa05040a1829302960a640ac84d909d2122c232846308ce0a24145828704ea09b4140831505520c3c0b4820d02e20c1c0bc81ff030207e40c481f303220bcc0cc81e1058a0b8c0d481d10366071c0de45ad800e004c222844703fa0bfc10182830616122c14345ab800e004c222844708ba1194243828105060a1c17a830b03ea080c17e45a980020024001831b06ca0d9c00e8135004e04dc11c824302720cb428e838f09fd) (q (ReplayFast.packedGroup 5 0xa5c2e1844908960efc130813f051a0514148829504ca053420683d90536056c0b0816902e205e4158818104de06242af8191016a066406a82c501860b3c2a4841704ed170e000800b0006003c0038013000a00441cb839907360c741d2845f076e005c09a8037007e04dc006826304ce09a40a081430526052c14c81590466097409d83e104da164c15482ab01760384097816902b6035407d813302e20a6c06180c701a203b409182b1029a150c137829507b60f4c14785570abe099412a83cb0a9211dc20b85968b7f00040058009002a000c0078007002600441cb839907360cd41d283ad088a126c24f83b70852005c00d8135026e0034131826704d209f40a081430526052c14c8159008608cc09c813b07c216a419b82370b8a12341ab84c709b613ac24284890916130c144828b04da0a04141831705520c440b4820f02e208240bc820303020bf40c481f503220bd40cc81e3058a0b940d481d3036607240de81bf038e0b540da82db04f206ac167827b058e09dc212819b083a16240c980b901ea062c06a80fb0306031c06580d7056215fc2a1826f07d60f6c1e985548b7700040058003001e001c009839707320e6c1d283ad088a0edc214826304ce09a413e814102860a4c0a5829902b216ec242848b04da0a0c154816902e205e40c081890322066416281a9036606f40e381d105c616fc0f045bb8002002c001800f000e004c1cb839907360e941d68445088e0edc214826304ce09a413e814102860a4c0a5829902b216e410882870616080c2dd828308c6119c13682a902d205c40bc8181031206440cc82c5035206cc0de81c703a20b8c2e181e08b7700040058003001e001c009839707320e6c1d283ad076e10a4131826704d209f40a081430526052c14c815905fa07d40f681e505ce07540e581c1036e06b4164819d032a06340c2817d02ea05b42dd846308ce09b414085c1055207cc0b482f302e207840bc82e3030207440c481c7032206f40cc81b303520b122ddc00100160024001800f000e004c0028011072e0e641cd831d066a0e941d6836506ce0d8c1ad83b70852005c0108135004e04dc131826704d209f40a081430526052c14c81590466090c09c813b065a0f842d4831f067216e410885c5091a16ec2d8805f011a11cc22d8063013209b42d9804d012a0aa42db85b50a2a147428c816902e608f41c683d702e205ac0bc82ab0302056c0c4829b032205340cc8295058a0a3c132840d0a8e042408b80ff0aae11fc230828504ee0c0c16782fb036a07cc0df81eb0392078c17281d28b8b00040048003000e001418d836506ce0d8c1ad8135007e) (ReplayFast.packedGroup 4 0x9ec13b82eb0842109413f8545087a10d4056859101aa03322e1c0070026111414185c305fa07d22dbc0010016000c0078007002600441cb839907360c741d283ad088a0edc2148017026a04dc131826704d209f40a081430526052c14c8159046604e409d83e10b8a12341ab85b1071a0e2c239846708b60a0c13682fd055207d40b481ed02e207940bc82e7030207540c481cb032207040cc81b7058a06b40d482c9036606740de8195038e06340e8818505c605f40ba816d055a057414e814f052e17042db817302d60aac0ad829b029a0a541478265081a10c41ec827f05d60bb40f582e503e6074c17d82d5060609e4142845908ee11fc2a4859501ce03ec07145b18012000c003836506ce0d8c1ad8135004e00fc09b825d048604e419685a9063e0ce428e8057012a018c04c804d011a14541a285388b8300040058003001e00441cb8399063a0cd41d283b7002e0034131826704d208cc1308543027e02ac14680d5028a0a44061829504ca053420683d9053615240ad8417055609dc0b582d102e60b1c0bd819b0306064c0c545c38002002c001800f002600441cb8399063a0cd41d283ad076e10a400b826304ce09a413e823305020bd40f182e503a607240df81b503560b1c0cd81930316060c0bd817302d6058c0ae829d029e))) (q (ReplayFast.packedGroup 3 0x1c009839707320e6c1ce8335074a0eb41b38363088e0d6c24d849f076e10a400b801b004204d4020813704c6099c134827d0282050c149814b05320564021823302720cb42d48337046e16e4108820b040a16b40fb85c506ae16c412f838b04ea16ec1fe842f077616fc143830b040616dc14082f703ca0b9c0ea81cb038206dc0d682c9033a06540c6818502fa05d40b685c309b213a423185af05120a2c1368225062e0aa41568515062205a40ae823d041e05c414e830902f2053c1008181052e07ec0c485c103ea064417a819903c60b1417281a903a606cc0e481bd037e071c16a81b503a20b6c13c82cf05c6) (q (ReplayFast.packedGroup 2 0xd5c2d8838b0b52100c20385ab0b7a098413681e3027e0b9414681d3028a072414a81bf029a06d414d81ab02b6068c155819d02d606540b9818d02f606140c1817d031605d40c9816d03360ab40d0815d03520a740d9814f037a0a5c0e3829103a20994171843105d609fa2d4c0010016002400a8003001e) (ReplayFast.packedGroup 1 0x40058003001e0e5c1cc839b063a0e941d683b7085204d409b826304ce09a413e8139027616e410885c5091a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x2000044002009000040002000090000000020880410002000260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000044002009000040002000090000000020880410002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183f3001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x80000008000000000000000000000000000000000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000000000000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183ef001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x80000000000000000000000000000000800000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xb440a68277052a0a3c132840d082e15222e6c0010016002400a8003001e001c0098011072e0e641ce8447076e0fcc2148017026a04dc13182670282050c149814b008608cc09d83ed07c216bc2de820505320564154816902e2173425d84d909d2122c2328467096e0a2414382750502170c2d681f703c60bdc17a81e503ea16dc0fd818d0402061418485c5041e155418880c7062e035414580b50942127c2b0827d04e609bc17382b103aa060c0e5818b03820afc0db819d035a0b222e6c0070026111422385af0b7a081414182ff03ee07bc0f385cd07ce17140c2818d0b96079417b8281091216d414345cb8002002c1ce85af0b6e172c13a45b58002002c00480150006003c0038013073a10a42d7845d04ea16dc2da81e5037207b40e181f5039a0bf40eb820305d20c2c13e8211094216ca2e6c0010016002400a8003001e001c0098011073a111c1db83f30852005c09a8137001a08cc09d83ed07c216bc2aa80c701d603fc06a80fb022e02ac05680b1016602d405b80bd017e030406d80e30212043408a85cd04ea150c1f285b10a8a11cc24482870b9e06140c685b703ca07b40fa82fd04060c2c10885b30942127c13e827305d20b040eb819f039a0b2c0e181b9035d173e00a8003001e001c009800500220c7422f83f30852005c00e801f026a009c01c803b007a00fc09b8247046608e412e8243027204ec09e83ed07c2173c1ff855f0ac6159c2b583c90796095c278848f04b616842dc85a3084608ec2cc825908fe165420a85490b3a13d42a845cf8002002c001800f000a00441cb8399063a0edc1f98017026a04dc1318267028208cc09c813b07da0f8413782b302e605ac155815b0536053414a828f04ca10342a383fd0ace0fdc2ae83c90ab51736000800b0006003c003801307320edc13385af08ba121c14085a905ee0a5c0f2814f0b960a740c6815d030a0ab40be817502d916be0008009002a001418c831b026a04dc1238139027a0cbc269839306f20ddc2d7832706e2140c2a080a50152029a2e5c003001e0fcc2148195033a068c0d581b5037e07240e985cb0b6608442d581e303b60b940ea827d03960eb40e08273036e0b040d681a5033d172e00480150006003c1f984290942127c13e827305ce0b040ea819f039606940e081b703591726000800b0006003c0098011072e0e6418e83b7002e04d409b826304ce08cc09d83ed07c21124225844d077e17042aa826103ca031c07f813f0b6e035408b828d031a02d405b8109028a061414a814d0536056c2e3826f056605cc0b585bf04ca10342a383fd077a159a2e3c3ff0abd1716000800b0006003c1cb8399076e098c13383e907ce09bc13082b3027e05cc146816b028a0aac14a815b053605322d4c00100160054001800f000e004c0028011072e0c7422f83f3002e04d401c8137048e098c119813b027a0fb41f08555018e03fc06a8117016602d405b80bb017a04242c9840304c204fc146829104ca10342a4854708e211dc20c83fd077a15ac2d483c90ab6158c12b84f10b31170e0048015000e004c2228043046207f417f820305060c2c26c821106260a222e0c0070026111422d846305020a0c17b82ff03ed16fe000800b0006003c1cb839907360edc131826702c60aac0ae826d053a0efc0a78261052e04fc148828c8b7b002400a80070026111c02182310432084c105830d04220a1c18984db051116de0ee85b703ae067c0e682cb038606e40d745b98002002c00a8003001e00441cb8399063a0edc1f98429026a04dc1318267028204ec1f085b90b4613242dd83ff04de156c159855d02e610340b5826505560a3c0ad8295053605322ddc0070026117c09a803d007e04dc12e813b07da15ac2a7825b093216822dcc015026a04dc09d83ed09be15ac277854e8b6f000c00783f308520654160819d04e60b241d681ad04fa06dc17381c103aa072a2dac0010016000c0078011072e0e6419a83b7002e04d409b800d04c6099c119813b07da0f841308543027e02ac14680d5028a031c14a85550ab205341f48461053609bc13b815b05a60aac164816b033a05cc0ca82b3031a06122d9c009002a010c118821706260c5c14484f3051516c600a80070026004422f8017026a04dc119813b07da0f841f283e70aaa031c06a80b70176164c26384c10ad116be000800b001200540018007002600141cb839907360c6c2238135026e04e409d832b065e0c8424e849b06f21404023809100c6026402a80850a1a0f8c28545ad8002002c001800f00220e641db83f30852005c09a813704ce08cc09d83ed07c2076c0ea81cb038206dc0d682c9033a06540c6818502fa05d40b682ad02ba0a740a782970b5a0f9c2aa80c701aa02d42b0826f0562060c0c58193057e066c13982c7075a06ac13e81b505ca06fc0e981c88b5b00040058003001e00441cb8399063a0edc00b8135026e00341318267046604ec1f683e104c2150c09f80ab051a03540a28291018e0a54132814d07b20a6c2aa815b07d20aac137816b056605ca2d5c0070026111c22e848705020a1c17a830b03ea080c17e45a980160054001800f000e004c00883b707e610a400b8135026e0034119813902760fb41f08555018e03ac06a80fb015602dc06080db0a861574232848709920fdc2d184df0acd) (q (ReplayFast.packedGroup 5 0x9cc13e85ad05060bfc0fb81ef03ce0ba40eb81cd038606e42e28555018e03ac07f80d501f6045c05580ad016202d405b80bd017e030406e80e30212043408a85a908e6122422e828704ea150c1f285450b7609bc157818103120af40cd82c70b6216ac13b82d305a20b240db819d03820afc0e5818b03aa060c17382b103ca0bbc0b881ed02d207d415482fd02b2080c0a9830b029a084414a8217051e086c132821f081a151c2188503068209fa2d5c011026a04dc09d83e108c2115c2ca45b1802a000c00783f3085204d409b813902760fb424784d10ad2159c27685a28b770054001800f000e004c0028011063a117c1f98429002e007409a8027007200ec01e803f026e091c119823904ba090c09c813b027a0fb41f083ff0b8e158c2b3856b0796095c247825b09e2168c2dd85a10846166412c847f0b2a10542a4859d09ea15422d4c00b0006003c1db800d05020bdc0f285cb031a06142d485b10a8516a6000800b0006003c0038013000a00441cc831906360edc09a8027006a04dc1238267048604e409e832b065e16bc2de844f08a6121c2d48297029e05540ad82ab02d605cc0bd82b3030609bc0c585c7057e11b41e5819d034606ac0da81bf0392074c17281e305da0bd42d581f504220bf410b85b3060a086c1ca821f044e140c28d825306820d242bd827f08f60a122e2c0010016000c007800700260014008839707320e7418c831b066a0edc00b8135004e00d409b824704c6099c0218233048604e409d813d04620cac19783ed07c216bc2de83e907ce09bc130813f051a051414a814d02a60564154816902e20ac40c1818b057e06740d181ab036a06fc0e481d305ca078c2e282c904ea11742d5828104220bdc17a8217062616cc0f282ed03ea086c144839505ce0bf410f8227099a13240ea83050a06146c0e582d704a60d0419e8349038209fc13c8285036e13d426782d10b4a09dc072847d01f603ac2ac45c58016000c00780070026004419a83b7002e04d409b800d046604ec1f683e1035a0b4c0db82770382072c0ea82e703ca0bdc140845d08c2150c2ac80ab01aa031a2d6c00100160054001800f000e004c1cb8399073a111c1db826304ce16bc2de82050976122c2328467096e0a1c13a82810b8607dc17b81e505ce07540e581c1036e06b4164819d057e062c0c185ad07d20f9c1378261056204fc0b8828d02d20514154829502b2054c0a645ad8002002c001800f00220e5c1cc831d066a0edc00b8135026e098c1338141046604ec1f683e10aaa031c07f80d5022e02d4084856104de0abc158818102e206240b482bd0552066c0ac82c702a6) (ReplayFast.packedGroup 4 0x5a40b882b10306062c17f81f705ee07942e5818d030a0acc0b9816b0556056c0aa829b029e09a414b83a507520a44139827d051a0afc173813f033a075413081cb0806070413a81b7035a0b222e0c0010016000c0078007002600441cb8399073a0c7422283b707e610a413182670b5e16f410285cd07b20f6c132826f08c6101c1df85c1050609d413081e5027e172c146818d0522061414b82b3029e05cc0aa816b02b605842df816904d205c41d283a9056209cc13e818305ce062c0ea82bf039606740e082c9036e06b22e6c0010016000c007801300220e5c1cc839d063a0cd41db83f30852005c09a813704c6099c119813b07da0f842d785bd040a1734224844b080e0efc2e0855504ea09840f280c701fe172409f80d5022e09a414680b502120e941d481450b8e09cc13e829504de0b9c0a681d502a6072c0ac81c102be06dc0b381ad02de0b24157819d03020afc0c4818b057a060c0cd82b1058e05c4168816904ee05840ad8155029e0a5c1488265081a105c2a445cd8002002c001800f000e004c0028011072e0e641cd839d06320c6c18e8335088a111c1db83f30852005c09a8137048e003413182670282050c149814b02a2055c1198139027604f419783ed07c216bc2de820504da0a9c0b3816f0b9a09a41d283a9064e))) (q (ReplayFast.packedGroup 3 0xacc0b9816b0556056c14d8269074a0ea4139827d057e0b9c0ce81d50592072c0d681c1036d172e000800b0006003c003801300220e5c1cc839b073a0c742228447076e0fcc214826304ce05042d785bd040a17341ec83db04ca09bc1478295029a054c0ac85c104da0aa40b481710562060c0c585cb0506122c232828704ea170c0fb82f703ca16dc0c68185056605cc0b582ab02b60a6c13483a5075209cc13e82bf05ce06740ea82c9039606b40e081b68b9700040058003001e00441cb839907360e7418e83b707e610a41318267028216bc2de82050b9a0f641ed826504de0a3c14a814d02a605642e0826d0552) (q (ReplayFast.packedGroup 2 0xa1c2e081e503da07d417e8203060a0c2c1428211071a0d541a582170b66086c1c0822b0a651706000800b0006003c003801300220e5c1cc839b073a0c741db83f30852098c13381410b9a0f641ed826504de0a3c14a814d02a605642e0826d055205a40b882b10306062c2e5828108ba09d42db818d030a) (ReplayFast.packedGroup 1 0x1c0098005002211142238135026e091c09e85af0b7a173423a83d70b960a0423384890506))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x2000008002009000440002000090000000020040410042000260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000008002009000440002000090000000020040410042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xacc13e850d037a09bc2468357038e0b541f4827903a2155417180eb05d603ec13f80df087a10e42c245d38002002c004801500060e5c1cc831d09f601d403f8065093a126c28045bb8002002c0048003001e00141cb831b063a13ec02283f3085204d409b806302720154195832f06420bd40f182e504fa0dbc1d6836b04e616b42dd83570a191746001800f000a00441f9842908ea0f5c1ed85d104de0a141598305030a0bf40c681f5032a0bd40ce81e30346076c0d581d5036a072c0df81c1039206dc0e981ad05ca069413e819f075a0b0413945c98002002c001800f000e004c0028011072e0e641cd839d063a11141db826304ce09d42e483d908ea0f5c1ed826504de16fc14185d1050a0c1417e81f503da07940ee81d7039a070c0dc81af0596067c2e6818d030a0acc0b9816b02c60aac0ae826d053a0efc0a78261052e04fc148828c8ba300040058007000a0e5c18e84fb008a04d401f8137048e09740318139027a017402f832b071a0d541a58539069a14ca2dfc0010016002400a800700260e6c26c84e908c6119c2e3826d0502084415585b302d607dc0b982f7056607940c281dd031a075c2e681cd033e070c16581b9035d1726000800b0006003c003801300220e5c1cd831d09f601141db8017026a00dc01f8137001a08cc12e8063027204ec02f832b07da0f842e483e907ce1124137826d0a860aac055812302d603540998173018e04bc1598559030a09540c68195033a0b240d681b70382072c0ea81db03c6173c23385bf07260de429b45cf80120054001800f000e004c19a844508be10a4141859305fe11840fb827703de0b4c0f381b9038607340eb81dd05d2079413e81ed093a07d42db82fd04220c2c10145c98002002c001800f000e004c008839707320c7422283b7002e04d409b826304ce08cc09d83ed07c2155406380eb01fe035407d8117015602d405b80bb0182036c08485c90896116c23183bf05020a0c13082ff027e07dc14682f703ca07740eb81cd038606e40d782cb033e17340c681850b72157c13782b302e605ac0b1815d053a053c14b829104ca10342a345b98002002c00a8003001e00441cc831d076e0fcc2148135026e099c09d83e107fe137c13785a30566133426481730aba05ac206816304ca0574148829d029e0a5a2e4c0010016002400a8003001e001c009839b088a0edc1f98429001a09b42a182ab07ca05ac0b985c908ce0a0c2dc83ff09be09bc2d182b309a606142db818d04220c2c10182fd03ea07b40f281dd0b9a075c0cf81cd0596070c0dc81ae8b7304d401e813702760fb42b5825b0b711736001800f07e610a40ca82c1033a09cc16483ad035a09f40db82e7038207540e545cb8002002c004801500060e5c1cc831d09f601d403f80650942127c28045c980120054001800f000e004c22f84290502164c25d84d909d212dc2b0826f056606140c68195033a0b240d681b70382072c0ea81db03c6171c10885b303ee0bdc0f282e704fa127425085be8b8f002400a80430462085c18983170512128c14545c5802a004c09a813702760fb426384c10ad1170e000800b00220e5c18e8017026a04dc1318141046604ec1f683e1028a0a3c1468265027e10341ec82610a8e0f9c0848555022e03fa2ddc0010016000c0078007002600441cb839907360edc00b8135026e098c133823302760fb41f0845d0806101c140826104da0bd409f81e3051a076c0a281d5052a072c0a681c1053606dc0ad81ad055606940b5819f02e60b040bd818d030606140c582b3057e09bc0ce83e907b6068c2aa81ab01fe04ac0da8117026606fc08981270392074c2dd81d88b83002400a80070026111402181fb05fa0804141830909b213a4107828905160c5c18845bf80120054003801308be010c140859305ea136427481f505120a2c0fd831704020c4410783088b7b002400a80070026111c02182090616083c14384db09d60a241458317062116ee000800b072e0c7419a84fb011e005c0148233013202240f182eb03b609fc0ea82dd03960b5c0e08279036e10f41688277083a10d421c858b0ae6110c122852b04f516e600a80070026117c00b8135007e04dc119825d02760fb405680b1016e02fc2a2854f0ad6126427785a08b6f002400a80430462085c1898317051213cc14545b58016000c00780070026004422283b7002e04d409b800d046604ec1f683e1041608142d885430156035406385590b6607dc17b828108fe119c1428283060a0bf22d9c0070026111422381fd05fe080c141830b09160a1a2d8c0070026111422e846505020a0c17b82ff03ed16be000800b072e0c7427d809b004a028c04f82410a2d16ae000800b001200540018005072e0e6418d831d09f6011403a809b003a04d40128027026e08e4121806300fe028c09c805100aa015c032809f06560cbc19084ff0b56140425085ad0a1a0e3c28e82410a2d16b6000800b000e004c1cb839907360c7427d8075088e04d409b807f027204ec03583e30a1516ae000800b0012000c002839706360c7427d8045026a009c09b824300c604e402a805706560cbc190836706c614741c7850c8b5300040058009000600141cb831d09f6011404d8135004a009c09b824300c6028c09c8057013e0cac197851b0a320e5412083670a2d) (q (ReplayFast.packedGroup 6 0x2640408083011616ac18f823709fa16a41ae83d7069216bc13e80c701d603fc06a80fb022e02ac05680e3022a150c1f385450a0a091429782570b960a0423985b303a60b940f182ed03d609fc0f982fb06060a1423d859e8b67004419a8135026e04ec1f081c905aa06fc13c81b508b20b3c2ca846104ed172e00280110b560c7c2d483d706920bd417982eb03e609fc17d8303050a120c23d859e8b7300040058007002600140088397002e006c09a813704c608cc09d83ed07c216ac18f82370b520f5c224844b089a118c1df855504c2031c075813f01aa03ec14680b70182036c2dc85668b6300040058003001e001c0098397073211141db83f304c6099c227845108ba119420185b105020a0c13081e5027e0a340a28295029a054c0ac82a902d205c40bc81810312172c0d0819b03260af40c5827303060e940bd826902e60a6c0b582ab02b5172e000800b002a000c007800700260014008839707320c7427d808f08be10a400b801b026a00c401f81370466097404c813b01020fb41f085ab063e08dc27e85a906ba093c1eb85af04fa06a40d981bd038e074417185cb03c2062c179818303e60ac417d826f0b660ffc1f48559018e035405a80b7017e158c2b584f10b4116be000800b00120054001800f000a00441cb839906320ccc18e833509f60114047801b026a009c0158031026e091c1218063013204e409e805700b2016c040808906560cbc2d5831f067208dc27e85a906ba093c1e3834906da0dbc25083ad06d60da429685af0a3e0d0c28e8249071614822e5c003001e0014008833507e6005c09a8137046604ec1f683e10b560c7c2d483d706920b9c17181d503c2072c17981c103e606dc17d85b30ab204ac09981270b960bd40fa82fd04060c141858285042216dc13982bf033a068c168827708f215d22dbc009002a126c24f85b68b97000400580090006003c0028397063a0cd427d804507e6005c09a8027026e08cc12180630272015c195832f0b560c7c0f182eb05ca074c0e481bf036a06ac16781a304ee06742bb8575057e10dc139827f06ce0e2c28e45b38002002c002839707320c7419a84fb008a023c00d8135006e00fc09b825d00c6026409c805f01020cac2d5831f067208dc27e85a906ba0d2412a8539072a0e4c2db82110616080c18182fd050a07d423e82f504ee078c16782e5036a074c0e481be8b5700040058009002a000c007800700260014008839707320e6c18c831b063a0cd427d804500ea111422383b707e610a400b801d026a00940138033006a04dc1318267008608cc11c824300c601fc09c813b04620144029805500ae01cc195832f06420fb41f08219042616ac1d283a9064e09cc2d6827d09fe140c2d4850d06a609441a8834f06be0e3c1ac837b04a60f5c1a4848d0a3a14fc120838709c616cc143830d040a172c13685d3089e114422a845d08ca100c2d88281050609840f2813f05ce0a340ea814503960a540e0814d036e054c0ac82a902d205c40bc818103120af40cd81a1035206cc0de85b50aaa15641f4826f0562060c0c582bf033a068c0d582d1036a09dc0df847d03920a140e9830505ca0bf40f181f505e916d606380eb01aa03ec05c80df0b0a09e416a81d305ba0b9413d82ed083e09fc22185868ba70004005839d0ba609d22e5c00b000e004c008845f002e04d401f81370466097409d83ed07c2112422685550b96031c06a80b7017e159c20f85a08ba700040058003001e001c0098011072e0e6c18e84fb011e117c1db8017026a00a409b800d0466026409d808301160fb41f0826d0ba616d428285550a5e031c12280d5015602b42a183e50a8916d6000800b00120054001800f000e004c00883970732111422f83b7002e04d409b800d04c6099c119813b07da0f841f483e704de09842a1813f01560a3406a8145018e0a542ac814d02a60564154816902e20ac40c1818b057e067416481ad036e07040e581d505ce07940f681f50b6a08442e384d90506164c17e847f060a0a122e9c00b0006003c00883b7002e04d409b800d046604ec1f683e1017604bc06a8133018e048c2aa83e70a8516ce000800b00120054001800f000e004c1cb839907360e741db826304ce131c26d8487090a122426085c704ea09b41408211041608142d981f705ee079417381d5039607040db81ad0592067415f818b0306172c1f483e704de0984158813f02e20a340b4814505520a540ac81530299172e0088017026a04dc119813b07da0f842aa856f018e035405b45ab8002002c001800f000e004c1cc839b073a11141db83f30852007c13382690b560cfc11d833b0b860a540a6829b02b6172c2e985b70422082c2de82050406172424384850912122c13a826d05020a0c15582fd02d607d40b982f502f6078c0c181db031607540c981cb0336070416381b7035606b40da82c9037e06740e482bf03a609cc17283ad04f91726000800b0012000c007800700260014008839707360c6c18e833509f60114222844707e610a400b8135026e08cc031813902760154195832f06420fb41f082870b921704227845508ba119420381f505020a0c13682f50b760aac0e9816b039205cc0df817b0ba206d40c181ab0316068c0c9819d0336065415f81a1031a09cc0d482cf030a0eb41b181b304ee) (ReplayFast.packedGroup 4 0x4d4018803f026e099c12e8099027602041f685ab063e08dc27e85a906ba093c1eb85ad074a16dc13482110416081413a85cd050612ec27484b70b4215842b5826f07fa16fc2e1815b052a0a6c0a645b98002002c001800f000e004c1cd8447076e00342d685b70422082c10283e70892150c13684870b620a1a2d6c001001600240038013000a0e5c1cc839d06360c7427d804500ea023c2228447003604d4013802d006200fc09b825d0486018c03f80990272015402b805f00e201cc040808906560cbc19085ab063e0ce411b84fd06ba093c2d785ad0a1a0de41ab853f072a147429c8385068e14b412585228b9b000400580090006003c0028011072e0e641cd831b063a13ec02283b70852005c09a8027008204dc13182670282050c149814b0466090c03181390276015402b832b065e0c841f683e10b560c7c2d483d70b5e09f41b383a506c616dc28e82690a1a084412f838b07220a6424683570616056410182fd03ea07b40f285cd031a06142dc826d055205a40b88179030206240c88199058a06a40d981bd038e074417181e10b9615541f483e704de0984159813f02e60a340b5814505560a540ad829b0299172e000800b0006003c0038013000a00441cb839907360c7427d808f08be0edc2148017003600a401c800d0466))) (q (q (ReplayFast.packedGroup 3 0xedc00b8135026e098c133823302760fb41f085ab063e16a41eb85ad093e0e942db82690422082c10285c501aa031c2aa855907d20f9c22485b904de09841368123027e04cc146812f028a0a540a6829b02b60aac0b58173056606140c68195033a0a1c2d88275059216fc2e745c58002002c00480150006003c00380130736111c214801b0b5608dc2d7827d0b5a126c24f85b70422082c2de8205040602ac05a80b7017e16e42e282870b8207d40f681e505ce07540e581c1036e06b40d2819f0b9a101c2d8826c8b9b00040058009002a000c007800700260014008839707320e7418e84fb011e111422f83b70036) (ReplayFast.packedGroup 2 0x127c1d285b704d208442de82030b8a0354063855507d20f9c224826f04c209b409f828d028a0a540a6829b02b60aac0b58173056606140c68195033a068c0d581b5037e07240e982e503c616e4244848b05020a0c17a82fd03e916e6000800b00120054001800f000e004c0028011072e0e641cd839d088e)) (q (ReplayFast.packedGroup 1 0x2c00480150006003c0038013000a00441cb8399073611141db8429002e04d409b826304ce08cc09d83ed07c216ac18f85a907ae16bc13e85ad0936) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x2000008002009000440002000090000000020040410042008260 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000008002009000440002000090000000020040410042008260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xe641cd8445076e098c13385c1040a16e4227845508ba1194201840705020a0c130826d05fe04fc2e281f7051a060c17b81450316079414a814d0b5a09a414d85b702b605cc0b582aa8b5b0004001800f000e004c002831906360cd422383f308520eec2168135006a04dc1238043027204ec09e8231065e16cc14383a507520c9c139827d057e0b9c0ce81d50346072c0d581c1036a06dc0df82d103920b5c13b81d305ca078c17682f503ea0bf4101830b0422085c189821b043e140c129834106e20cf413f828904f210e421a84cf0b0a162c06f80fb01ed16e6000800b000e004c0028011073a111422385b3050e09d42dc81e503da07d40fd82010612083c10a85ad08ea0f5c2d58269064e170c0fe82fd03ee0a0c17b84670501170e0038013000a111c09a8027026e090c09c832b065e17042d9828704060c14185828504220e3410b851b044e086a2d6c0010016000c0078007002600441cb839907360c7419a844508be0edc1f984290776005c09a8037007e04dc006826304ce08cc12e813b07da0f842e082050b5a09b42e185c50306062c2d482610a8604fc055828d01aa030c06380d10aaa15641f485af04aa09bc13482b3074a0ea40b9827304fa05ac15f82ab033a056c1648155029e0a5c1488265081a152c23b84170b2e09dc23382d3050606e417f81c303ee07340f781d703ce0ba22d4c0010016002400a8003001e0014008839707320c6c18e83b707720fec00b8135026e098c1338141046604e409d832b065e0c841f683e107860ecc1e7855504ca09bc06380eb051e0acc06a80fb052a05cc05b80e5029a05ac2b382ab07ee123c1f1815b053609a419385a909d216c425183790516143411183148b5300040038013000a004418c831b088a111c22f8135006a010409b8247008604e409e8231065e16cc14382830b260bf423982030616084410b83130436087c281825306e216a4144825f0b4916e6000800b0006003c008839707320e6c18e83b7002e04d409b800d04c6099c0a0823302760fb41f085b90b5a09b42e281830316171c13485af0aaa031c06a80ab0a860ecc1e7826504de0a3c159829502e605340b5829b0556056a2e3c003001e0fcc21483a5075209cc13e82bf05ce06740ea82c9039606b40e081b68b8b00040058003001e0e5c1cc831d076e098c133817b02e605ac155815b02aa053c14b85c504c204fc146814505220a54132814d07a2054c137815905620aa40b881688b8b00040058003001e0e5c1cc831d076e098c133814107660f3c132826f051e0ac414a8171029a05a40a982a902b116a60058003001e001c00980050022111c1db83f3002e04d40138137048e00340218233048604e409d813d04620cac19783ed07c217042d9828704060c141858211042e0c4c10d8289044e134428d8349078a0a1423f8559018e03ac06a80fb015602cc07185430b2a0f0c1e7840f0ab616a22e1c00b0006003c00883b7002e04d409b800d046604ec1f683e1017604bc06a8133018e048c2aa83e70a8516e6000800b0006003c008839707320e6c18e83b707e610a4131826702820f641ed85ab04ca09bc134828f074a0ea414a827304fa0534173815303aa05640e581c1036e06b4164819d057e062c0c182b102e205a40b082a902b609b40aa83bf029e098414b813f05220a322d9c0010016000c0078007002600441cb839907360e7418e8445076e0fcc214826304ce05042e08205090e1214244848b04ea09b42d9828105060f641ed82ff04ca09bc0fb828f05ee0a540f2814d0b72054c0c68159030a0aa42d5816904d205c41d283a9056209cc13e818305ce062c0ea82bf039606740e082c9036e06b22e0c009002a001c0098447008608c410c821304160c341088287042e0c4c26d84eb062e0a24251828a8b7f0004005800700260e740f682f503ca0a042dc845d04e916f6000800b001200540038013073a111c02184e909161194233828704ea0a042dc81e505ee16c40fb84a303fa0a2c10183170616085c10845b9832a16e40ce81d50592072c0d681c1036d16ee0048015093a128414484f3051516e6001800f07e610a40ee82e703ae09f40e683ad038609cc0dc82c1035e0b2c0cf45b583b616d40ea819f039606940e081b7035916de000800b0006003c1cc831d076e099c0be82b302ea09bc0b683d1055a09940ae8291053a053c14b45b58006003c1f98429032a0b040ce827303460eb40d5827d036a0b940df81d3039116ce00580150006003c003801300220edc1dc83fb002e04d409b800d046604ec1f683e1098e121c260856d016e03bc06a80fb018e035c2aa83e70a8516c60048015000e004c223804304621364245846705120a1c140831305ee08440fb830b040607f22d7c0010016000c007839707320edc131826707d20f9c1378261056604fc0b9828d02d60514155829502b60a6c0a645ad8016003c009801107720fec00b8135026e08cc09d83ed07c2112422685550ace031c06a80b68b5700040058003001e00441cb839907360c741db826304ce05041ec83db04ca09bc14782b3052a05cc0a6816b0536058c0ad815d05560a74136814f077e0a5c1308291051a04fa2d4c00f00220ee41fd8017026a04dc119813902760fb41f08555018e03ac06a80fb016e036c2b383f70ab9) (ReplayFast.packedGroup 2 0x9f417481d7039a070c0dc81af0b8a09cc160819f034a0b2c0d68275036e11740e0828103960bdc0ea81e505cd17160048015000e004c2228447008608c42d982870b7206342da85bd03c60a0c2df81f505fa080c1858211042e0c4c18b849b093e0a24279828a8b730614000800b0006003c0038013072e)) (q (ReplayFast.packedGroup 1 0x4c1ce8445088e0fcc21480430462170410285b3050e16e40c685b50b7a078c14185bf05fe07d40fb82fd03de080c0f3830b0422085c18983170b76) (ReplayFast.packedGroup 0 0x2002c001800f000e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000008002009000840002000090000000020040410002000260 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000008002009000840002000090000000020040410002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190469)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x800000000000000000000000000000008000 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x23047d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x8000000000000000000000000000000080000000000000 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183b5001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  by_cases h_79 : (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1)
  ·
    have b79 : plus l z d 79 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 14 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_79)
    by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
    ·
      have b15 : plus l z d 15 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_15)
      exact peel_all [31,159] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b15,b79]) rfl
    ·
      have b15 : plus l z d 15 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
      by_cases h_91 : (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1)
      ·
        have b91 : plus l z d 91 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 26 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_91)
        by_cases h_27 : (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1)
        ·
          have b27 : plus l z d 27 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 26 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_27)
          exact peel_all [55,183] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b27,b91]) rfl
        ·
          have b27 : plus l z d 27 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 26 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_27) (eq.mp a))
          by_cases h_71 : (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1)
          ·
            have b71 : plus l z d 71 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 6 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_71)
            by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
            ·
              have b7 : plus l z d 7 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_7)
              exact peel_all [15,143] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b7,b71]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,25,40,46,54,65,100,103,121,138,143,156,159,169,183,205] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b23,b27,b32,b50,b51,b60,b69,b71,b78,b79,b84,b91,b102]) rfl
          ·
            have b71 : plus l z d 71 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 6 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_71) (eq.mp a))
            by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
            ·
              have b7 : plus l z d 7 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_7)
              exact peel_all [5,6,9,15,25,30,40,46,54,65,100,103,121,138,142,156,159,169,183,205] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b7,b12,b15,b20,b23,b27,b32,b50,b51,b60,b69,b71,b78,b79,b84,b91,b102]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,25,30,40,46,54,65,100,103,121,138,142,156,159,169,183,205] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b27,b32,b50,b51,b60,b69,b71,b78,b79,b84,b91,b102]) rfl
      ·
        have b91 : plus l z d 91 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 26 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_91) (eq.mp a))
        by_cases h_27 : (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1)
        ·
          have b27 : plus l z d 27 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 26 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_27)
          by_cases h_93 : (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1)
          ·
            have b93 : plus l z d 93 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 93 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 28 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_93)
            by_cases h_29 : (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1)
            ·
              have b29 : plus l z d 29 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 28 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_29)
              exact peel_all [59,187] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b29,b93]) rfl
            ·
              have b29 : plus l z d 29 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 28 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
              exact peel_all [159,187] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b79,b93]) rfl
          ·
            have b93 : plus l z d 93 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 93 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 28 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_93) (eq.mp a))
            by_cases h_29 : (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1)
            ·
              have b29 : plus l z d 29 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 28 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_29)
              exact peel_all [5,6,9,25,40,46,55,59,65,100,103,121,138,156,159,169,182,186,205] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b23,b27,b29,b32,b50,b51,b60,b69,b78,b79,b84,b91,b93,b102]) rfl
            ·
              have b29 : plus l z d 29 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 28 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
              exact peel_all [5,6,9,25,30,40,46,55,58,65,100,103,121,138,156,159,169,182,186,205] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b27,b29,b32,b50,b51,b60,b69,b78,b79,b84,b91,b93,b102]) rfl
        ·
          have b27 : plus l z d 27 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 26 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_27) (eq.mp a))
          exact peel_all [5,6,9,25,30,40,46,54,65,100,103,121,138,156,159,169,182,205] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b27,b32,b50,b51,b60,b69,b78,b79,b84,b91,b102]) rfl
  ·
    have b79 : plus l z d 79 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 14 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_79) (eq.mp a))
    by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
    ·
      have b15 : plus l z d 15 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_15)
      by_cases h_91 : (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1)
      ·
        have b91 : plus l z d 91 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 26 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_91)
        by_cases h_27 : (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1)
        ·
          have b27 : plus l z d 27 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 26 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_27)
          exact peel_all [55,183] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b27,b91]) rfl
        ·
          have b27 : plus l z d 27 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 26 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_27) (eq.mp a))
          exact peel_all [5,6,9,25,31,40,46,54,65,100,103,121,138,156,158,169,183,205] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b27,b32,b50,b51,b60,b69,b78,b79,b84,b91,b102]) rfl
      ·
        have b91 : plus l z d 91 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 26 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_91) (eq.mp a))
        by_cases h_27 : (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1)
        ·
          have b27 : plus l z d 27 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 26 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_27)
          exact peel_all [5,6,9,25,31,40,46,55,65,100,103,121,138,156,158,169,182,205] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b27,b32,b50,b51,b60,b69,b78,b79,b84,b91,b102]) rfl
        ·
          have b27 : plus l z d 27 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 26 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_27) (eq.mp a))
          exact peel_all [5,6,9,25,31,46,54,65,100,103,121,138,156,169,182,205] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b23,b27,b32,b50,b51,b60,b69,b78,b84,b91,b102]) rfl
    ·
      have b15 : plus l z d 15 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
      by_cases h_93 : (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1)
      ·
        have b93 : plus l z d 93 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 93 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 28 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_93)
        by_cases h_29 : (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1)
        ·
          have b29 : plus l z d 29 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_29)
          exact peel_all [59,187] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b29,b93]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          exact peel_all [5,6,9,25,30,40,46,58,65,100,103,121,138,156,158,169,187,205] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b29,b32,b50,b51,b60,b69,b78,b79,b84,b93,b102]) rfl
      ·
        have b93 : plus l z d 93 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 93 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 28 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_93) (eq.mp a))
        by_cases h_29 : (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1)
        ·
          have b29 : plus l z d 29 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_29)
          exact peel_all [5,6,9,25,30,40,46,59,65,100,103,121,138,156,158,169,186,205] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b29,b32,b50,b51,b60,b69,b78,b79,b84,b93,b102]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          exact peel_all [5,6,9,25,30,40,46,58,65,100,103,121,138,156,158,169,186,205] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b23,b29,b32,b50,b51,b60,b69,b78,b79,b84,b93,b102]) rfl
