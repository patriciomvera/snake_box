import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124802288115811)) (leaf 58384753)) (.fork (.fork (leaf 4506025) (leaf 940910596906454227163330347068)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4407687) (leaf 138005018599603)) (leaf 448073278175)) (.fork (leaf 55433817) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132506789159081)) (leaf 50064736314)) (.fork (.fork (leaf 53926305) (leaf 1129066605497276867736515969096)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4440547) (leaf 141304224768245)) (leaf 466194883345)) (.fork (leaf 56924943) (leaf 107212249784323))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 129207986053219)) (leaf 43488321625)) (.fork (.fork (leaf 5014110) (leaf 1049843277800734667185862017064)) (leaf 66526426882073))) (.fork (.fork (.fork (leaf 4424105) (leaf 140204577906811)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 102814739554331)))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 137997233119323)) (leaf 435857973953)) (.fork (.fork (leaf 54680061) (leaf 1228113899115955198962762645616)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4473289) (leaf 767577834835439091427274178582)) (leaf 476799378221)) (.fork (leaf 57842559) (leaf 118211393151111))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 125908377247941)) (leaf 39729766433)) (.fork (.fork (leaf 4538829) (leaf 1000319630567095617528907464724)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4407755) (leaf 139105066770555)) (leaf 452771472107)) (.fork (leaf 55810695) (leaf 97318390292525)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 134702322065461)) (leaf 52615184480)) (.fork (.fork (leaf 54319569) (leaf 1158785629363652716749034520660)) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4456905) (leaf 703197093815532109814848192524)) (leaf 470893077275)) (.fork (leaf 57285435) (leaf 113812943986823))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 130307766132963)) (leaf 46843117578)) (.fork (.fork (leaf 53385567) (leaf 1074605100974805312646807699506)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4424193) (leaf 141302345441441)) (leaf 461630923525)) (.fork (leaf 56531679) (leaf 105015105872015)))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 138004481400955)) (leaf 441898509007)) (.fork (leaf 55040553) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4489645) (leaf 871577492225609516479488393248)) (leaf 29140078338053)) (.fork (leaf 58383297) (leaf 123705863954577))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 124807926014083)) (leaf 38118957065)) (.fork (.fork (leaf 4522497) (leaf 990405230067978467210733617168)) (leaf 53328528793625))) (.fork (.fork (.fork (leaf 4407727) (leaf 139104127393965)) (leaf 451160662759)) (.fork (leaf 55630449) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 133605897822307)) (leaf 51407077454)) (.fork (.fork (leaf 54122937) (leaf 1134023806189564056888371396682)) (leaf 69826438291535))) (.fork (.fork (.fork (leaf 4456865) (leaf 141304358985967)) (leaf 467805692693)) (.fork (leaf 57105189) (leaf 112706183635021))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 130304007577645)) (leaf 45099130993)) (.fork (.fork (leaf 52822711) (leaf 1064700371365736244199323451438)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4424137) (leaf 140204578824415)) (leaf 460020114175)) (.fork (leaf 56351433) (leaf 103915460059181)))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 138001394393243)) (leaf 437603017411)) (.fork (.fork (leaf 54860307) (leaf 1257824460501553204927940493436)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4489617) (leaf 822024830477183337389646970892)) (leaf 7147429601283)) (.fork (leaf 58039191) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 128108474212521)) (leaf 42280214599)) (.fork (.fork (leaf 4555189) (leaf 1030033818471898054197563752480)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407799) (leaf 140200551768223)) (leaf 454382281457)) (.fork (leaf 55990941) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 134705812644067)) (leaf 53823291506)) (.fork (.fork (leaf 54499815) (leaf 1198399711211152762293703704676)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4465183) (leaf 752720740753933180650568089616)) (leaf 473711993635)) (.fork (leaf 57629541) (leaf 116008879808643))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 15 31 8 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 132503030833321)) (leaf 48185458718)) (.fork (.fork (leaf 53598585) (leaf 1109252612881106658073752371264)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4440493) (leaf 141304224555201)) (leaf 464584073995)) (.fork (leaf 56728311) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 138004616012003)) (leaf 443509318355)) (.fork (leaf 55237185) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4489725) (leaf 931005867666333555936184696888)) (leaf 34636831121435)) (.fork (leaf 58384695) (leaf 123709085556937))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 124806046703747)) (leaf 58384765)) (.fork (.fork (leaf 4522433) (leaf 955748349207967563039883952259)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4407711) (leaf 139100905971885)) (leaf 450892194535)) (.fork (leaf 55597677) (leaf 96217938911367)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 132507057627309)) (leaf 50601672770)) (.fork (.fork (leaf 53959077) (leaf 1129071441495703231432567619656)) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 4440571) (leaf 141304358904033)) (leaf 467537224469)) (.fork (leaf 57072417) (leaf 109411004637315))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(endC h 61 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 130303738880045)) (leaf 44562194537)) (.fork (.fork (leaf 5021876) (leaf 1059748007188411278803332268172)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4424117) (leaf 140204578660475)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 138001260044443)) (leaf 437334549187)) (.fork (.fork (leaf 54712833) (leaf 1242968575382764907675556429942)) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4473317) (leaf 787387293610801321311109234718)) (leaf 478275953455)) (.fork (leaf 58006419) (leaf 120406926319643))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 125909316690019)) (leaf 41206341687)) (.fork (.fork (leaf 4555177) (leaf 1025081454921766890906921844766)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4407779) (leaf 139105067163771)) (leaf 454113813233)) (.fork (leaf 55958169) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 134702859460661)) (leaf 53286355050)) (.fork (.fork (leaf 54352341) (leaf 1168690358751333830316596068440)) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4456945) (leaf 737863646672391243276268879882)) (leaf 472369652513)) (.fork (leaf 57465681) (leaf 114912724066449))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 131405532717255)) (leaf 47380054034)) (.fork (.fork (leaf 53565813) (leaf 1084492905179650891422031331382)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440469) (leaf 141303419363537)) (leaf 463241732871)) (.fork (leaf 56695539) (leaf 106113677910161)))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 138004481728683)) (leaf 442166977231)) (.fork (leaf 55073325) (leaf 88521357615247))) (.fork (.fork (.fork (leaf 4489713) (leaf 911196409186092210184164016208)) (leaf 31338296188937)) (.fork (leaf 58384669) (leaf 123708011454623))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 124808731320451)) (leaf 39058595863)) (.fork (.fork (leaf 4538755) (leaf 990414902064831194602836918288)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4407735) (leaf 139104664330421)) (leaf 452503003883)) (.fork (leaf 55777923) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 133606032564323)) (leaf 51944013910)) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4456879) (leaf 693292364427837485998026178580)) (leaf 470624609051)) (.fork (leaf 57252663) (leaf 112713163448397))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130306960629837)) (leaf 46173003905)) (.fork (.fork (leaf 53188935) (leaf 1064700371882249584611865772078)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4424169) (leaf 140204713140347)) (leaf 460288582399)) (.fork (leaf 56498907) (leaf 105014032031887)))) (.fork (.fork (.fork (.fork (leaf 4276583) (leaf 138003407790235)) (leaf 440556167885)) (.fork (.fork (leaf 54893079) (leaf 1267728283084220674327277469824)) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4489633) (leaf 871577492225609515379708264480)) (leaf 13745036271621)) (.fork (leaf 58203051) (leaf 121510599237781))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 129207851311203)) (leaf 42686259806)) (.fork (.fork (leaf 4563499) (leaf 1049828770395719859609753681960)) (leaf 66524279119897))) (.fork (.fork (.fork (leaf 4424081) (leaf 140200686117039)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 137997098901595)) (leaf 54628696190)) (.fork (.fork (leaf 54532587) (leaf 1223161534459014884902752075886)) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4473257) (leaf 762606125262424593148619816980)) (leaf 473980461859)) (.fork (leaf 57662313) (leaf 118208171532423))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 132505178579145)) (leaf 49259331630)) (.fork (.fork (leaf 53762445) (leaf 1109271653573455062324326301760)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440525) (leaf 141304224768221)) (leaf 464852542219)) (.fork (leaf 56892171) (leaf 106115691307167)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 138005018271867)) (leaf 443777786579)) (.fork (leaf 55401045) (leaf 91818818592899))) (.fork (.fork (.fork (leaf 4497955) (leaf 931005867666333557036501631032)) (leaf 40133852209157)) (.fork (leaf 58384725) (leaf 123709622509769))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 124805778268291)) (leaf 58384761)) (.fork (.fork (leaf 4506097) (leaf 945862961526514563876414799934)) (leaf 51129505521691))) (.fork (.fork (.fork (leaf 4407707) (leaf 138005152948451)) (leaf 448207512287)) (.fork (leaf 55450203) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 132506789388457)) (leaf 50467438656)) (.fork (.fork (leaf 53942691) (leaf 1129071441200555326253214793800)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 4440549) (leaf 141304358904001)) (leaf 466329117457)) (.fork (leaf 57056031) (leaf 107213323526147))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 130303738617901)) (leaf 43756789853)) (.fork (.fork (leaf 5021748) (leaf 1054795642494563965795006758954)) (leaf 66526963769369))) (.fork (.fork (.fork (leaf 4424109) (leaf 140204578398331)) (leaf 457066963705)) (.fork (leaf 56187573) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 137997233135739)) (leaf 435992208065)) (.fork (.fork (leaf 54696447) (leaf 1238016210762704572061983604852)) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4473315) (leaf 767577834835439091427274276886)) (leaf 476933612333)) (.fork (leaf 57990033) (leaf 119311441666247))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 125909316427875)) (leaf 40132468775)) (.fork (.fork (leaf 4538837) (leaf 1015176725534081272640691126410)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4407759) (leaf 139105067032699)) (leaf 453979579121)) (.fork (leaf 55827081) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 134702591025205)) (leaf 52883652708)) (.fork (.fork (leaf 54335955) (leaf 1158785629363652716749034913876)) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4456943) (leaf 713101823203226734181224775696)) (leaf 472235418401)) (.fork (leaf 57449295) (leaf 114912723574861))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 131405532487823)) (leaf 47245819920)) (.fork (.fork (leaf 53401953) (leaf 1079557465668652625655670014100)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4432411) (leaf 141303419248833)) (leaf 461765157637)) (.fork (leaf 56548065) (leaf 105015105904807)))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 138004481663099)) (leaf 442032743119)) (.fork (leaf 55056939) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4489665) (leaf 886434585716887172541300916262)) (leaf 30238650343447)) (.fork (leaf 58384665) (leaf 123708011454609))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 124808194449539)) (leaf 38521659407)) (.fork (.fork (leaf 4530727) (leaf 990414901474535384244131266576)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407731) (leaf 139104127590573)) (leaf 452368769771)) (.fork (leaf 55646835) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 133605898084451)) (leaf 51809779796)) (.fork (.fork (leaf 54139323) (leaf 1138976170883411369896697168012)) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4456873) (leaf 668530539777937239348428750854)) (leaf 470490374939)) (.fork (leaf 57236277) (leaf 112711552868493))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 130306155323469)) (leaf 45636067449)) (.fork (.fork (leaf 53002939) (leaf 1064700371882249584611597336622)) (leaf 67623924883483))) (.fork (.fork (.fork (leaf 4424165) (leaf 140204578857083)) (leaf 460154348287)) (.fork (leaf 56367819) (leaf 103916265447477)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 138001528610971)) (leaf 440421933773)) (.fork (.fork (leaf 54876693) (leaf 1267728283084202655529647472768)) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4489627) (leaf 841863304062557166928214392852)) (leaf 11545476112387)) (.fork (leaf 58186665) (leaf 121510062301261))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 128108474425541)) (leaf 42548682827)) (.fork (.fork (leaf 4555235) (leaf 1030033819615609698666218192928)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4407803) (leaf 140200686117023)) (leaf 455456154355)) (.fork (leaf 56007327) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 137997098901563)) (leaf 54494462076)) (.fork (.fork (leaf 54516201) (leaf 1208304440598833875863278780520)) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4473219) (leaf 757673105447744466510940487698)) (leaf 473846227747)) (.fork (leaf 57645927) (leaf 117111747322053))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 132505178579089)) (leaf 48453926946)) (.fork (.fork (leaf 53746059) (leaf 1109271653573446052925511303232)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440501) (leaf 141304224686273)) (leaf 464718308107)) (.fork (leaf 56875785) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 138004750229731)) (leaf 443643552467)) (.fork (leaf 55253571) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4489729) (leaf 931005867666333557035696324664)) (leaf 37933755179011)) (.fork (leaf 58384717) (leaf 123709622493385))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 124807791796355)) (leaf 58399683)) (.fork (.fork (leaf 4522457) (leaf 965653078595662189055595044870)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4407723) (leaf 139103322218701)) (leaf 451026428647)) (.fork (leaf 55614063) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 132507192107241)) (leaf 51004375112)) (.fork (.fork (leaf 53975463) (leaf 1129071441495734758279226654792)) (leaf 69825498701903))) (.fork (.fork (.fork (leaf 4456849) (leaf 141304358985919)) (leaf 467671458581)) (.fork (leaf 57088803) (leaf 109412615250051))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 130303739125805)) (leaf 44964896879)) (.fork (.fork (leaf 5218508) (leaf 1064685864255900868649226977326)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4424129) (leaf 140204578791547)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 138001260109979)) (leaf 437468783299)) (.fork (.fork (leaf 54843921) (leaf 1252872095844639916863203786938)) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4473333) (leaf 807196750615330164414538596358)) (leaf 478410187567)) (.fork (leaf 58022805) (leaf 120407194820635))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 127008827564131)) (leaf 41743278143)) (.fork (.fork (leaf 4555181) (leaf 1030024147065341137164166103072)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4407791) (leaf 139105067229307)) (leaf 454248047345)) (.fork (leaf 55974555) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 134705544077493)) (leaf 53689057392)) (.fork (.fork (leaf 54483429) (leaf 1193447346517305449837751713954)) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4456961) (leaf 742796666782183246296282071052)) (leaf 473577759523)) (.fork (leaf 57613155) (leaf 114912858316945))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 131405666967751)) (leaf 48051224604)) (.fork (.fork (leaf 53582199) (leaf 1084509830362490931463398277174)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440475) (leaf 141303419363565)) (leaf 464449839883)) (.fork (leaf 56711925) (leaf 106114751766697)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 138004481728715)) (leaf 443375084243)) (.fork (leaf 55220799) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4489723) (leaf 931005867408065628105368862776)) (leaf 33538661785629)) (.fork (leaf 58384693) (leaf 123709085556881))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 125907840344261)) (leaf 39192829977)) (.fork (.fork (leaf 4538825) (leaf 990414902064898750246514917392)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4407751) (leaf 139104664461493)) (leaf 452637237995)) (.fork (leaf 55794309) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 133606435217507)) (leaf 52212482138)) (.fork (.fork (leaf 54303183) (leaf 1158785629216065251710269030484)) (leaf 70926620958809))) (.fork (.fork (.fork (leaf 4456897) (leaf 698225385127853240133640929290)) (leaf 470758843163)) (.fork (leaf 57269049) (leaf 113811198713999))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 130307497500845)) (leaf 46574649350)) (.fork (.fork (leaf 53205321) (leaf 1064700371882249584611865968686)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4424189) (leaf 141302345244833)) (leaf 461496689413)) (.fork (leaf 56515293) (leaf 105014166282395)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 138003542139035)) (leaf 440690401997)) (.fork (leaf 55024167) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4489643) (leaf 871577492225609516479219892256)) (leaf 18143619768329)) (.fork (leaf 58219437) (leaf 122606352326811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 129207851573347)) (leaf 42951385169)) (.fork (.fork (leaf 4972590) (leaf 1049843277505555235159850156072)) (leaf 66526426865689))) (.fork (.fork (.fork (leaf 4424097) (leaf 140203907735727)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 101717107974313)))) (.fork (.fork (.fork (.fork (leaf 4260145) (leaf 137997233119291)) (leaf 434381398715)) (.fork (.fork (leaf 54663675) (leaf 1228113899115946189564484649072)) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4473269) (leaf 767577834835412069279418597398)) (leaf 476665144109)) (.fork (leaf 57826173) (leaf 118210990497927))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 132506252353741)) (leaf 49796268086)) (.fork (.fork (leaf 53778831) (leaf 1124119076801887445271303995462)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440533) (leaf 141304224768237)) (leaf 466060649233)) (.fork (leaf 56908557) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 138005018534011)) (leaf 447939044063)) (.fork (leaf 55417431) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4506001) (leaf 931005867666333557036501762104)) (leaf 48929945346057)) (.fork (leaf 58384737) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124802288115811)) (leaf 58384753)) (.fork (.fork (leaf 4506025) (leaf 940910596906454227163330347068)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4407687) (leaf 138005018599603)) (leaf 448073278175)) (.fork (leaf 55433817) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132506789159081)) (leaf 50064736314)) (.fork (.fork (leaf 53926305) (leaf 1129066605497276867736515969096)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4440547) (leaf 141304224768245)) (leaf 466194883345)) (.fork (leaf 56924943) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 129207986053219)) (leaf 43488321625)) (.fork (.fork (leaf 5014110) (leaf 1049843277800734667185862017064)) (leaf 66526426882073))) (.fork (.fork (.fork (leaf 4424105) (leaf 140204577906811)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 102814739554331)))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 137997233119323)) (leaf 435857973953)) (.fork (.fork (leaf 54680061) (leaf 1228113899115955198962762645616)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4473289) (leaf 767577834835439091427274178582)) (leaf 476799378221)) (.fork (leaf 57842559) (leaf 118211393151111)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 125908377247941)) (leaf 39729766433)) (.fork (.fork (leaf 4538829) (leaf 1000319630567095617528907464724)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4407755) (leaf 139105066770555)) (leaf 452771472107)) (.fork (leaf 55810695) (leaf 97318390292525)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 134702322065461)) (leaf 52615184480)) (.fork (.fork (leaf 54319569) (leaf 1158785629363652716749034520660)) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4456905) (leaf 703197093815532109814848192524)) (leaf 470893077275)) (.fork (leaf 57285435) (leaf 113812943986823))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 130307766132963)) (leaf 46843117578)) (.fork (.fork (leaf 53385567) (leaf 1074605100974805312646807699506)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4424193) (leaf 141302345441441)) (leaf 461630923525)) (.fork (leaf 56531679) (leaf 105015105872015)))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 138004481400955)) (leaf 441898509007)) (.fork (leaf 55040553) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4489645) (leaf 871577492225609516479488393248)) (leaf 29140078338053)) (.fork (leaf 58383297) (leaf 123705863954577))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 124807926014083)) (leaf 38118957065)) (.fork (.fork (leaf 4522497) (leaf 990405230067978467210733617168)) (leaf 53328528793625))) (.fork (.fork (.fork (leaf 4407727) (leaf 139104127393965)) (leaf 451160662759)) (.fork (leaf 55630449) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 133605897822307)) (leaf 51407077454)) (.fork (.fork (leaf 54122937) (leaf 1134023806189564056888371396682)) (leaf 69826438291535))) (.fork (.fork (.fork (leaf 4456865) (leaf 141304358985967)) (leaf 467805692693)) (.fork (leaf 57105189) (leaf 112706183635021))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 130304007577645)) (leaf 45099130993)) (.fork (.fork (leaf 52822711) (leaf 1064700371365736244199323451438)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4424137) (leaf 140204578824415)) (leaf 460020114175)) (.fork (leaf 56351433) (leaf 103915460059181)))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 138001394393243)) (leaf 437603017411)) (.fork (.fork (leaf 54860307) (leaf 1257824460501553204927940493436)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4489617) (leaf 822024830477183337389646970892)) (leaf 7147429601283)) (.fork (leaf 58039191) (leaf 120409073868827)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 128108474212521)) (leaf 42280214599)) (.fork (.fork (leaf 4555189) (leaf 1030033818471898054197563752480)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407799) (leaf 140200551768223)) (leaf 454382281457)) (.fork (leaf 55990941) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 134705812644067)) (leaf 53823291506)) (.fork (.fork (leaf 54499815) (leaf 1198399711211152762293703704676)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4465183) (leaf 752720740753933180650568089616)) (leaf 473711993635)) (.fork (leaf 57629541) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 132503030833321)) (leaf 48185458718)) (.fork (.fork (leaf 53598585) (leaf 1109252612881106658073752371264)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4440493) (leaf 141304224555201)) (leaf 464584073995)) (.fork (leaf 56728311) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 138004616012003)) (leaf 443509318355)) (.fork (leaf 55237185) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4489725) (leaf 931005867666333555936184696888)) (leaf 34636831121435)) (.fork (leaf 58384695) (leaf 123709085556937)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 124806046703747)) (leaf 58384765)) (.fork (.fork (leaf 4522433) (leaf 955748349207967563039883952259)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4407711) (leaf 139100905971885)) (leaf 450892194535)) (.fork (leaf 55597677) (leaf 96217938911367)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 132507057627309)) (leaf 50601672770)) (.fork (.fork (leaf 53959077) (leaf 1129071441495703231432567619656)) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 4440571) (leaf 141304358904033)) (leaf 467537224469)) (.fork (leaf 57072417) (leaf 109411004637315))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 130303738880045)) (leaf 44562194537)) (.fork (.fork (leaf 5021876) (leaf 1059748007188411278803332268172)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4424117) (leaf 140204578660475)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 138001260044443)) (leaf 437334549187)) (.fork (.fork (leaf 54712833) (leaf 1242968575382764907675556429942)) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4473317) (leaf 787387293610801321311109234718)) (leaf 478275953455)) (.fork (leaf 58006419) (leaf 120406926319643)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 125909316690019)) (leaf 41206341687)) (.fork (.fork (leaf 4555177) (leaf 1025081454921766890906921844766)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4407779) (leaf 139105067163771)) (leaf 454113813233)) (.fork (leaf 55958169) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 134702859460661)) (leaf 53286355050)) (.fork (.fork (leaf 54352341) (leaf 1168690358751333830316596068440)) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4456945) (leaf 737863646672391243276268879882)) (leaf 472369652513)) (.fork (leaf 57465681) (leaf 114912724066449))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 131405532717255)) (leaf 47380054034)) (.fork (.fork (leaf 53565813) (leaf 1084492905179650891422031331382)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440469) (leaf 141303419363537)) (leaf 463241732871)) (.fork (leaf 56695539) (leaf 106113677910161)))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 138004481728683)) (leaf 442166977231)) (.fork (leaf 55073325) (leaf 88521357615247))) (.fork (.fork (.fork (leaf 4489713) (leaf 911196409186092210184164016208)) (leaf 31338296188937)) (.fork (leaf 58384669) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 124808731320451)) (leaf 39058595863)) (.fork (.fork (leaf 4538755) (leaf 990414902064831194602836918288)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4407735) (leaf 139104664330421)) (leaf 452503003883)) (.fork (leaf 55777923) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 133606032564323)) (leaf 51944013910)) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4456879) (leaf 693292364427837485998026178580)) (leaf 470624609051)) (.fork (leaf 57252663) (leaf 112713163448397))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130306960629837)) (leaf 46173003905)) (.fork (.fork (leaf 53188935) (leaf 1064700371882249584611865772078)) (leaf 67623924949019))) (.fork (.fork (.fork (leaf 4424169) (leaf 140204713140347)) (leaf 460288582399)) (.fork (leaf 56498907) (leaf 105014032031887)))) (.fork (.fork (.fork (.fork (leaf 4276583) (leaf 138003407790235)) (leaf 440556167885)) (.fork (.fork (leaf 54893079) (leaf 1267728283084220674327277469824)) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4489633) (leaf 871577492225609515379708264480)) (leaf 13745036271621)) (.fork (leaf 58203051) (leaf 121510599237781)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 129207851311203)) (leaf 42686259806)) (.fork (.fork (leaf 4563499) (leaf 1049828770395719859609753681960)) (leaf 66524279119897))) (.fork (.fork (.fork (leaf 4424081) (leaf 140200686117039)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 137997098901595)) (leaf 54628696190)) (.fork (.fork (leaf 54532587) (leaf 1223161534459014884902752075886)) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4473257) (leaf 762606125262424593148619816980)) (leaf 473980461859)) (.fork (leaf 57662313) (leaf 118208171532423))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 132505178579145)) (leaf 49259331630)) (.fork (.fork (leaf 53762445) (leaf 1109271653573455062324326301760)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440525) (leaf 141304224768221)) (leaf 464852542219)) (.fork (leaf 56892171) (leaf 106115691307167)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 138005018271867)) (leaf 443777786579)) (.fork (leaf 55401045) (leaf 91818818592899))) (.fork (.fork (.fork (leaf 4497955) (leaf 931005867666333557036501631032)) (leaf 40133852209157)) (.fork (leaf 58384725) (leaf 123709622509769))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 124805778268291)) (leaf 58384761)) (.fork (.fork (leaf 4506097) (leaf 945862961526514563876414799934)) (leaf 51129505521691))) (.fork (.fork (.fork (leaf 4407707) (leaf 138005152948451)) (leaf 448207512287)) (.fork (leaf 55450203) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 132506789388457)) (leaf 50467438656)) (.fork (.fork (leaf 53942691) (leaf 1129071441200555326253214793800)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 4440549) (leaf 141304358904001)) (leaf 466329117457)) (.fork (leaf 57056031) (leaf 107213323526147))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 130303738617901)) (leaf 43756789853)) (.fork (.fork (leaf 5021748) (leaf 1054795642494563965795006758954)) (leaf 66526963769369))) (.fork (.fork (.fork (leaf 4424109) (leaf 140204578398331)) (leaf 457066963705)) (.fork (leaf 56187573) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 137997233135739)) (leaf 435992208065)) (.fork (.fork (leaf 54696447) (leaf 1238016210762704572061983604852)) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4473315) (leaf 767577834835439091427274276886)) (leaf 476933612333)) (.fork (leaf 57990033) (leaf 119311441666247)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 125909316427875)) (leaf 40132468775)) (.fork (.fork (leaf 4538837) (leaf 1015176725534081272640691126410)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4407759) (leaf 139105067032699)) (leaf 453979579121)) (.fork (leaf 55827081) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 134702591025205)) (leaf 52883652708)) (.fork (.fork (leaf 54335955) (leaf 1158785629363652716749034913876)) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4456943) (leaf 713101823203226734181224775696)) (leaf 472235418401)) (.fork (leaf 57449295) (leaf 114912723574861))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 131405532487823)) (leaf 47245819920)) (.fork (.fork (leaf 53401953) (leaf 1079557465668652625655670014100)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4432411) (leaf 141303419248833)) (leaf 461765157637)) (.fork (leaf 56548065) (leaf 105015105904807)))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 138004481663099)) (leaf 442032743119)) (.fork (leaf 55056939) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4489665) (leaf 886434585716887172541300916262)) (leaf 30238650343447)) (.fork (leaf 58384665) (leaf 123708011454609))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 124808194449539)) (leaf 38521659407)) (.fork (.fork (leaf 4530727) (leaf 990414901474535384244131266576)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407731) (leaf 139104127590573)) (leaf 452368769771)) (.fork (leaf 55646835) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 133605898084451)) (leaf 51809779796)) (.fork (.fork (leaf 54139323) (leaf 1138976170883411369896697168012)) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4456873) (leaf 668530539777937239348428750854)) (leaf 470490374939)) (.fork (leaf 57236277) (leaf 112711552868493))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 130306155323469)) (leaf 45636067449)) (.fork (.fork (leaf 53002939) (leaf 1064700371882249584611597336622)) (leaf 67623924883483))) (.fork (.fork (.fork (leaf 4424165) (leaf 140204578857083)) (leaf 460154348287)) (.fork (leaf 56367819) (leaf 103916265447477)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 138001528610971)) (leaf 440421933773)) (.fork (.fork (leaf 54876693) (leaf 1267728283084202655529647472768)) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4489627) (leaf 841863304062557166928214392852)) (leaf 11545476112387)) (.fork (leaf 58186665) (leaf 121510062301261)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 128108474425541)) (leaf 42548682827)) (.fork (.fork (leaf 4555235) (leaf 1030033819615609698666218192928)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4407803) (leaf 140200686117023)) (leaf 455456154355)) (.fork (leaf 56007327) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 137997098901563)) (leaf 54494462076)) (.fork (.fork (leaf 54516201) (leaf 1208304440598833875863278780520)) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4473219) (leaf 757673105447744466510940487698)) (leaf 473846227747)) (.fork (leaf 57645927) (leaf 117111747322053))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 132505178579089)) (leaf 48453926946)) (.fork (.fork (leaf 53746059) (leaf 1109271653573446052925511303232)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440501) (leaf 141304224686273)) (leaf 464718308107)) (.fork (leaf 56875785) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 138004750229731)) (leaf 443643552467)) (.fork (leaf 55253571) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4489729) (leaf 931005867666333557035696324664)) (leaf 37933755179011)) (.fork (leaf 58384717) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 124807791796355)) (leaf 58399683)) (.fork (.fork (leaf 4522457) (leaf 965653078595662189055595044870)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4407723) (leaf 139103322218701)) (leaf 451026428647)) (.fork (leaf 55614063) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 132507192107241)) (leaf 51004375112)) (.fork (.fork (leaf 53975463) (leaf 1129071441495734758279226654792)) (leaf 69825498701903))) (.fork (.fork (.fork (leaf 4456849) (leaf 141304358985919)) (leaf 467671458581)) (.fork (leaf 57088803) (leaf 109412615250051))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 130303739125805)) (leaf 44964896879)) (.fork (.fork (leaf 5218508) (leaf 1064685864255900868649226977326)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4424129) (leaf 140204578791547)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 138001260109979)) (leaf 437468783299)) (.fork (.fork (leaf 54843921) (leaf 1252872095844639916863203786938)) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4473333) (leaf 807196750615330164414538596358)) (leaf 478410187567)) (.fork (leaf 58022805) (leaf 120407194820635)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 127008827564131)) (leaf 41743278143)) (.fork (.fork (leaf 4555181) (leaf 1030024147065341137164166103072)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4407791) (leaf 139105067229307)) (leaf 454248047345)) (.fork (leaf 55974555) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 134705544077493)) (leaf 53689057392)) (.fork (.fork (leaf 54483429) (leaf 1193447346517305449837751713954)) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4456961) (leaf 742796666782183246296282071052)) (leaf 473577759523)) (.fork (leaf 57613155) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 131405666967751)) (leaf 48051224604)) (.fork (.fork (leaf 53582199) (leaf 1084509830362490931463398277174)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440475) (leaf 141303419363565)) (leaf 464449839883)) (.fork (leaf 56711925) (leaf 106114751766697)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 138004481728715)) (leaf 443375084243)) (.fork (leaf 55220799) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4489723) (leaf 931005867408065628105368862776)) (leaf 33538661785629)) (.fork (leaf 58384693) (leaf 123709085556881))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 125907840344261)) (leaf 39192829977)) (.fork (.fork (leaf 4538825) (leaf 990414902064898750246514917392)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4407751) (leaf 139104664461493)) (leaf 452637237995)) (.fork (leaf 55794309) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 133606435217507)) (leaf 52212482138)) (.fork (.fork (leaf 54303183) (leaf 1158785629216065251710269030484)) (leaf 70926620958809))) (.fork (.fork (.fork (leaf 4456897) (leaf 698225385127853240133640929290)) (leaf 470758843163)) (.fork (leaf 57269049) (leaf 113811198713999))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 130307497500845)) (leaf 46574649350)) (.fork (.fork (leaf 53205321) (leaf 1064700371882249584611865968686)) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4424189) (leaf 141302345244833)) (leaf 461496689413)) (.fork (leaf 56515293) (leaf 105014166282395)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 138003542139035)) (leaf 440690401997)) (.fork (leaf 55024167) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4489643) (leaf 871577492225609516479219892256)) (leaf 18143619768329)) (.fork (leaf 58219437) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 129207851573347)) (leaf 42951385169)) (.fork (.fork (leaf 4972590) (leaf 1049843277505555235159850156072)) (leaf 66526426865689))) (.fork (.fork (.fork (leaf 4424097) (leaf 140203907735727)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 101717107974313)))) (.fork (.fork (.fork (.fork (leaf 4260145) (leaf 137997233119291)) (leaf 434381398715)) (.fork (.fork (leaf 54663675) (leaf 1228113899115946189564484649072)) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4473269) (leaf 767577834835412069279418597398)) (leaf 476665144109)) (.fork (leaf 57826173) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 132506252353741)) (leaf 49796268086)) (.fork (.fork (leaf 53778831) (leaf 1124119076801887445271303995462)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440533) (leaf 141304224768237)) (leaf 466060649233)) (.fork (leaf 56908557) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 138005018534011)) (leaf 447939044063)) (.fork (leaf 55417431) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4506001) (leaf 931005867666333557036501762104)) (leaf 48929945346057)) (.fork (leaf 58384737) (leaf 124801751244899))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x69c0cf457b8002002c001800f06b60d74118823304820a7c14e8181031e0a3c0cb8173033e05ac0d38163035e056c15c8153049e053413d83e507ce08ec11a823906f209d4117813f025204e412f826904c515e600080070026004417582fb05fa0ffc2008017023e048410e824104ba00ec1048123024a049c173839903da079c2bb8137027a050c210844d082a104c217825504b2091411d82db04f2076c0a882cf02b2073c0b081c702d206fc0b881b9051a06cc0bf81ab053a068c0cd81930542060c148817502da15e42ba827b046e054c0ad8163050605ac11e817307260a3c0c08297053e090c0c882a70772066412381a10832103c0d482b30a4206c406581b701b206f406181c50ab207342288457059a092c0ec831f060a0b6427581e503fa0b940f54579802a000c007801105fa005c08f8121043a09041048125024e0e642bb8137027a0514139826d046e0d841b3823907ce093c15d81b1035206840cc8191054a0a7c1238181052a1064207828f048605cc1db83b9077605ac29082810142032c06e823d0166036407e83bd0136030c079853d0ace13042ac45778002002c1ad835d046208cc09582610266099c131823504be0d7c094822e8aeb0004003801300220bac17d82fd07fe100400b811f02420874120825d007608240918125024e0b9c1cc81ed03ce15d40a9815b02c605ac0b9828f030215dc0c88199034206a40d881b7037a07140e6856f048a15cc12c82db03b607540e8857104a610842178255059a0b3c0ec81cf05b2071c0f281bf03d60b840dc82e5036607f40d582b30346066c0c982a70542091c14b8419081e090c1db83b90a42032c06c80c30ab21144247845704b6092c18f833b09d515c60048015000e004c1ff825d00760b9c16382c9039e06fc1678571057609540f2849508e60b8412d845d049d15ce003801307fe097401d82e703da079c0f081dd089a113c129825505a215cc0e882c9037d15be00380130802097401d82e703da079c225856f04b20b6c0ed45778002002c1ad835d046208cc1208189053e060c1228291077e0f041e18175045e08d411d816d0252059412f815d04c60554134827d0272051c13745758002002c1ad835d046208cc0a6827b028e08ec137837906f604e41178235025209a4131825e8ae7002400a80070026090412e803b05ce125c23f844b0892091411d827b02a6056c0b1816b02e60a3c0c0829f032206640d081a9036206dc15d81bd049e0b1c22e81cf04b60b3c17081db03ca077a2b8c00700260ffc20081d3059e076412a82d9089e09622b7c00700260ffc20a841f04a6095416382cf039d) (ReplayFast.packedGroup 4 0x8ec16d82d904f2076c0f281510ae20b840ac81b104b605840d4833702d206840b88199051a064414f8181051e05cc0b5816302b6054c13d814504e604fc1368139046e0d8411c83730af608d411782690252098c12f457d800e004c1ff840104ba00ec17381ed03ce07840ee81d505a2076c12a82db089e09622bdc001002a001c009801105d20bac1ff8017003e047c090824104ba00ec104812505ce0e640f681e703c207742bc82530aea06f416381cf03020a54147824302e60edc1dc83bb02d60a0411e8389070a0ef428e80a101ba02cc07e808901e614ac29c847b07ea084412a82d1059e07440ed82c903be0b040f2825103d60c3417281f509a115d6000800b0006003c1ad835d046208cc1208577026e04f40a181b7036206a40d08199032206240c1829102ea05b40b2815d02aa15d40a28273027e09b409c823706c20d9c11c837307ce08d412782690572098c0d7825f034e04a40cf822f032e0de41df818f0476091413c829d02a205fc0ac828d02c205c40b445758002002c001800f06b60d7411882330482052c2ba8151046e05641b0836702c205a40b8828d02fe15ec12283bf07820f0c1178235047604a413e827b04be054c131815b04d2058c09c816b027e05cc13a828f047206041f38187049e063c15c8197035e)) (q (ReplayFast.packedGroup 3 0xc0078007002600141ad835d07fe100408f8121046208cc120825d0076048c17381ed03ce15dc09b813d028615e41298575037a15bc1638245039e15f40e882c9037e15c412a82cf03b6077c16d81e504b20b8424b847f089215cc12d823b028a09cc22e833704f204fc136824f02a204e411b82bb02b20d840d88161047206a40b48373034205c411a8199051a09a40c88263053e097c2bd8129045d15c6000800b00120054001800f000e004c002835b06ba100408f8121046208cc120825d0076048c17381ed03ce15dc09b813d028615e41298575037a15bc1638245039e074c0ec857d03a21254227841d04b2) (ReplayFast.packedGroup 0 0x40058009002a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4000000000000000040002001001040042000090000020050400410402010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000040002001001040042000090000020050400410402010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5d9)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x2020220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6a412781a108de0664152824707aa161c2c284450882152c2a180bd01b203422c2c58504ad161e00882fd002e047c0188121043a082409383cb064a089412b8543088a03442a580d90179160e008838f002e047c0188121041204941cc85830a3a148411285868b13001c009840104ba00ec17381ed03ce071c16481cf04a60b3c22681db05b609622c3c1b9036606ac0d1819b0b0e094c16281cd059a07642c4857f0b1a0a7c0c88199034206a40d881b70b0206f40ed82c7059e073a2c6c24103020a3c0b9816b02c6056c0a9827b028a16342be824e8aff001417e825d00760b9c0f681e703c20ae415d81bd036215fc0d481cf03420b3c0cc81db05aa0a940ef824703ca110412b83190b1515f6000800b00120054001800f000e004c002835d05d20bac200811f006e048412e803b0456048c173831d08fe0f941f38259046a15ec16c857d04f2079411b815103d60b8417b815905ca096c0b0828103ea080c1a0833902d208f42688287073a0c0411f832909ed1636000800b0006003c1ae83670aea08dc1b9857d0469162e12e803b05ce07ac17082e50402080c10285848b13000400480150006003c0038013000a004417482fb05fa10041c78017023e048410e824104ba00ec1048125024e0b9c1e581ed03ce15cc09a84970926121412c82db05b2076c16981e5059e07ac0e782e5058e07ec0de82bf036e0ae40d8824f03520cd41b3833303420aac11b819904d606441528143053e091c13c8181052a11040a8828f0486095c0ac8173063205ac2748281062e0c5411e825104920fcc25c83cf0a1214ec07f810b0209161e000800b00120054001800f000e004c002835d05fa1004120825d00760b9c0f681e7089a110c20c8259048e0b6c15282a703320a7c0d0818103520a3c0d88173036e0aec0b581bd02c607140ad81cd02a60b3413d81d905a6051416c825703ca0c640f582e105ca080410182050b0a124c12783670aea08dc1b9857d046916160038005023e00dc090821d0456048c093831d04b60cdc1a0835509fe140418d83c909e9160e002801105fa0e3c00b811f024208741048123024a049c1cc83cb07720eac2298243052a0a7c0c88199034206a40d881b7037a16040ed82cf039e071c16381bf04a606e421781b30356068c0cd82a7048e0f5420c840f0a3e156405580c301ca02cc06c80fd010e031c078850d0a4a0dfc1c585228b03002400a80070026100412e803b05ce07b40f381df05b6079412c82e1092e11fc226825b04a61174164824f037e0aea2bbc0010016002400a8003001e001c009800500220d6c1ae82e905d610041c78017023e00c401b81210462097401d82090456048c09282e7063a0e640f681e70ae604d40b8857702d20ca40b0827f02b208f40a88279028615ec09e826b06e60f9c09b8237046a099c1b382f7025e093c12f8129045e0e241df851d0a3e09141dc822504860a4c14e818f032e067c0d381af057206f42bf81cf059e076c0ef82db03ca09640f582e1092e0b9412d81f504060d0419c84f7060213422bfc2fd038e0b1c0df8253057610640d8824703520a940d081988af300040058009002a001c009801106b60d74200838f002e047c090821d0462090412e803b0412048c092812705ce0e641e581ed03ce11e423d849508e6113c20f842108ee11d412c824504a60b6c0ed81d503a20b240df8579046a15c40d881a9034206640c8829f0afe0a340b8816902c209fc0ac823d02a209e40a1857b027a0e1c09b8267025e097c094822f0712147429483ab0112149405980a28aff002c00882fd071e005c08f8121043a00341048125024e0e641e5817f052a0a7412182a507720eec123851d0a4a0f5405180b90166036403f80c70a0a0df4286457d8002002c008835b071e005c08f8121046209041048125073215cc09a826b04da050c09b827904ce0544097815904be0584140812902d208f4117817107120a3428e82950772090a2b8c009002a097401d82e7036e0aec0de824f058e11740e7825b0ae20b840f245798016002400a8003001e090412e803b05ce0db41ca83730af609e40a8815902c205a40b8828d0af2093c22e857504b609ec170815303ca056c2b88163039e05ac1638173037a0a3c0db818103620a7c0d48191034206622bcc2bb0af206c414f81a9032206840cc457b8006003c2b981350276050c138826b04720d8411b457980220e3c08f8121043a0494093839907960a5412183bb0a4a02e4078811701b203f408e80c701be039c08882bb036206a40d0819903220a7c2bc457780220e3c00b811f024208240928399050a15dc11f839f0a3915e600882fd071e005c00f811f005e00dc090821d04ba08241158123024a049c1cc83cb02fe0a5414e8243031e0a941dc8197048e14cc290819f07aa11042288563034e143c1ed81af04220fcc2a582b9044606f416082c704a2073c19181d30ae20b4c0f2825703d60d4418b82e503fe13b22bbc171050a05a411f827f073a08f22bac003001e15cc09a836706d208dc11c827304d515ce000800b06b60d74118812b025a04c4132812f046a097c1af8129045d15c6003801307fe10040e982cf03b2095416c844f04b115be005801300220e3c00b811f024208741048123024a049c1cc83cb0806101428e83ab0a49) (ReplayFast.packedGroup 6 0xa940b8824702d20f5413f850d070e08f22c5c00100160054001800f000e004c008835b06ba0e3c00b811f0242087411882410412049c1e58573083a11241bc837b045e08d4094825f025e099c09b813d028605240a781570b160a340b8816902c209fc0ac823d02a2052c2ba83e7070e159c04d80b3013a0284051850d085615ba2c5c0010016001c009800500220ffc200838f002e047c090821d04ba00ec1048125024e0b9c1cc83cb03da079c2b98403080a104c20e84490786094c12a8259048a0b6c0ed82cf039e0b1c0de81b7036206a40d0819903220a7c0bf8295053a090c0c783b90776065c28e819f0196069c06c81af017206d429281bb0846111416281cd059a076416982d904ae0794192858a8ae700040058009002a000c007800700260014008835d05fa0ffc200838f002e047c090821d001a090412e803b0412049409382e707320f2c0f681e703c207742b981350276050411d8277029e055c0af816702de0a2c2bc80a10196037408a80b301b203f408e807f0106021c0448095012e026c05c80bb017a030c074810f0b0a15ec0b48171051a05fc2bb846f08fe11cc1f283e708da096412a823505b60b440ed81d1059e16240e781bf037206cc0d581a30336160420a842f048a141414e8571048e0a9c152829f03320a540d0824303520eec0d88525036e0dfc29181bd0706071428681cd08760b340ec82d305b2095c0f283250632162a2b8c011023e048410e812707960f54207854a8b030004005800700260014008835b05fa105c00b811f0062048410e82310482082409383cb04a6155c163840708120efc0de822f036e04a40d8825f035204bc0d08267033204dc09e857504f6054c0ad816302d605cc1478181030e063c1528197048e067c1ea8543034e152c1128441035e108c0da81bb058a073416681d905a60b6412b858b03c915d6001800f028a09cc136823906c208da2bbc015000e004c200825d00760b9c0f681e70aee06fc2ba82590ace0b6c21081db04a607540e882c88aeb001c00983ff04ba00ec17381ed03ce07840ee844d089e094c12a82c905a207422bbc015000e004c1ff825d00760b9c0f681e703c207742bb8483089611342278481048a094c12a829d05a207442ba8199034206a40d8858103b615c22bac00b001e004417e838f002e047c090821d04120494093839907960644152829f048e0a541ea82430a1e0ee41dd83b50a660db42894577802a001c009801108020e3c08f8121043a097401d8125024e0b9c1cc83cb03da079c12c856705b611e420f842108ea076c12282530a4a15c41dd81b1048606a414a81a1053e06640c8457b8002002c00a8003001e001c009801106b60d7420b838f002e047c0198121043a08c410481270796058413f8159047a054413c81430af604f41b98387026e08d4286850904ce10ec1eb83af025e097c094822f071214ac113847b0ab91616000800b00120054001800f000e004c002801106b60d741ff8401082e0e3c00b811f0066048410e82310482097401d8209024a049c1738399079607b40f381e103ba125c24a8493090a122412c82550a4a0b6c168837f0a46076c0e882cf0b12073c0df81b9036606ac0d1819b0b0a0a340b8816902c205640a88279028615ec09e8373070e04dc11a850d0a12099c21d83d7075e04bc12f8129045e0e2429582270ab91616003801300220bf420b838f002e047c090821d048208240928127079605fc0c28585048a155c14e848f0aee091c15282a703320a7c0d08181052a06a41478243036205cc15d816b049e058c0ad815304f615d41c383b50a1115de008811f0242087409281270732106420785588af3002400a8007002600441ff8401023e0484120825d0076049417381ed03ce07840ee857904aa0b440e88577051a05fc0c28589037e161c24b8493090a096416d81db059e073c2c28245053a063c0cb819f034e06bc0da858303751616000800b0006003c003801300220d6c1ae838f002e047c090821d046209041048125024e0f2c20a83bf0782094c1178235058e04a40de825f036e04bc0d88267035204dc0d0813d0332050c0c88279031205440c18159052205d40b6816502ba055413e8585032e067c0d381af0572093c1b38369046e09b40a2827504f608e40a9815b02c60a0c0b5823d02e60e1c147829704860ee41da83bd0a1214e407f810b02091616001800f00220bf41c78017023e048410e82410412049409383cb031e0a8c0c3824703020a541ea828f048605cc1dc816b02c60a040ad823d02a609ec0a2827304da08dc1b08239076a0ef4287853901fe042c08245878002002c00a8003001e001c009801106b60d741c78017023e048410e82310482082409383cb0b0e061c14e8181052a0914147824308960efc1e08173045e08d40b5812902c6097c0ad812f02a6099c13d8137028a04f4136814304e608dc13c836102a208e40ac83e7076a0a042b3823d01360e1c059809d0a11161e0058009002a003c0038013000a004417e8401002e047c090821d04ba00ec104812705ce0f2c0f681e7031e065c0cf81a7035e06d40dd8583048a101c204840b082a112c1298259058a0b6c0e681db059a0b3c0ec82d3039e0b6416381e5037a07ac17081b705720b9412d81b10402080c102845d067e)) (q (ReplayFast.packedGroup 2 0x7b40f3857308061014209841d08920f0c1bc837b04a6095412c8245045e08d416d812903b6097c167812f039e099c1638137037a04f40db8143036205240d4814f0342055c0cc815f0322059c14f816f0516162c24984850912149405180b90166036404180c70196144c28e83b904860a4c14a829d051a) (ReplayFast.packedGroup 1 0x40058009002a003c003801300220d6c1ae82fd07fe10041c78017023e048410e82310482097401d8209024a049c17383990796)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4000000000000000040002001002040042000090000020050400410402010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000040002001002040042000090000020050400410402010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5d9)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2020220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x8dc0958209024a0e642b8813504d6050c2bb823504f209ec0a8814504e60564136823902c20a0409b8169047a099c0b8812f04c205dc12f8233052604a4121822f07720eec1de83b5071214e428e80f301fa03722c2c0010016002400a8003001e001c009800500220bac17e836306ca0dac197832d0802116c00b811f02420874006823704ba08240918125024e0c7417883990ae204d41358577031e0a940cb8247033e069c0d781b5057206ec12781c3092611fc1f381cb04b6096411c82cb05b209cc0eb81d905ae0b340f181cd05be0b14172825303ee1054209842f0832103c26e823b08a209ec2ac81530156030c0ad80b301b20a0c03f80cb047a14141c4851e8ae7001c0098401038a15cc0e68259059a0b640ec457b8002002c001800f000e004c1ad835d06c6100411882370aee08d4209844907860de41298259048a08bc16382d9025206f40ec825f036e0b3409781b1039a099c0d482c5026e06840dd826d033206d40a28191035e052c14f81a702a2067c0ac819702c2063c0b4857d02ee05c22c1c0010016000c007801106b60d741768363046208dc0958577046a0edc1c78393048608cc11e829704c205ec1338175026e05b41368283028a056c0a5815302a2160c0ac81af0af6069c0c3819f032e063a2b7c1890542064412281990ade06840de81a9036e06c22c1c003001e001c009836506d6053413d8275047608e420983e704a6093c16381bd057115e6000800b00120054001800f000a00441ad835d05d60bb41b1836b065e0cb422d811f02420874118823704ba04ac01d8123024a049c173831d05e215dc11a81eb05c20b9412d81f7092e124c242848909ba093c22882bb036206a40d08199032215e412982c7037a0ae40d781a7033e065c0c78187030205ec0ba816d02ca05740aa8581071e15ec119815904c20544133814b026e051413645818002002c001800f000e004c008835b06c6105c00b811f024208c411b8209024a0e642b8813504d6050c2c0825f025208bc1bc83bf0476155c1228279012a0a740a880b302fe0564050817902c205cc0b4816b02e20a040bb823d05260e2412183b90a391606000800b0006003c009801106ba0d8c00b811f024208dc1048125073215dc11a812f04ce04dc1368145029605440ac816102d205c40bb857d04860ee42bf823b080610141e1851d048a028406e829d016603f40bf8083011203cc0bc851302e605ac140823d077a149c1ba85388aff00040058003001e00441ae82ed06c60d9400b811f0242087411b8209024e15dc11a827d04f6051c13a815304de08e40ad8139050609a411e8263077a08cc1e583b5070e14e42848105021603fa2bec00100160a4c14a829d02f209140b983c302d608ec0b1827b02b6054a2bcc0010016002400a8003001e001c009801106b60d7417683630656116c00b811f006e00e4090821d001a08c411b82090456049409383990ae204d413581430aee08d420a8413048a08ec14f8279030205440bd815902ea05840b6816902ca05c40ae817702aa09f40a3826f027209a42bc857b0afa08bc282812900fe036c12f80b301fa098c04e80a3015e02c407782330796149429183870a1a14241f583f708760ed42b4822d0ad515ee00883b70726090c11e8295050205e40b9816a8afb004417e8017023e048410e8209024a049c1cc857d0772090c1498295053a05e41528173048e05ac20784190502156411e80c307120364065851e8afb004417e811f024208740928127073215f4065857b01b2090c0618293053a0a94123840f083215622bec01105fa005c08f8121041204941cc851d0a420e2420c823d048e0a04152816b053a05cc0bf81788af700040058003001e00441ad835d05da0d8c00b811f024208741188237025608240938577046a028406e80b301fa0204044809701d203cc2bd815b02a609ec0a2826d026e099c130823307960dbc1da85088af7003c003801305fa105c00b80330412058c141816b047a05cc1c48385077a14ac0bc853d0a72089c0bf84bb06ee0a742ae8507054a0f4412345798002002c001800f00220d6c1ae82ed06c60d9400b801d003e047c090821d001a08c411b812b0412083c0928127073215c409a826b0aee08d411c851304e609d404180eb04f609b405980fd02a604dc04e809f0142036c0ad82670a0a0a0c130823d04660e4c1c483cb07061474286850907720fdc108851a8aef00040058009002a000c00780070026004417e836306ca0dac1ff840108b6005c08f8121046e097401d8209024a0b9c1cc81ed03ce15c409a826b06da0e541b983e506f60f0411c824f04760914139827b02a6056c0b1816b02e605e40bf829d031e065c0cf81a7035e0ae40de81c5039a15cc12c82db03b615d40e781c7058e06fc12982bb084206c412a81a9059a06840ec819905b2064415281e5053e091c17082950832096c1218485091e0edc1dc85330a4202ec06c80ca8aeb002400a800700260ffc22d825d00760b9c0e982cf03b2095416c849503ca0b8412d457380120054003801307fe116c12e803b05ce125c226844f04b6094c12a82e1058e07940e781df03b60b3a2b8c00100160d6c1ae8231025604b40988265025e08d412f835f025208ba2b7c00700260ffc20a841f04a6095416382cf039d) (ReplayFast.packedGroup 4 0x2400a8003001e001c009836b080215dc0ed81d503a207240e0857108e6113c20f841d0842093c12c82450476094c15e85750366073c0d582c7034606f40cd82b9032606bc2b781a70b06067c0cb818f053a05fc0bc817302d6058c2c3815b02a515c6003801307fe15dc0ed857104a915de0048015000e004c200845b04ba00ec17381ed03ce077c16d81e504b20b8424b825a8ae300040058003001e001c009801106b60d741b18401023e04841188237024a15c409a826b028615dc11a82cf039e071c0df81b9036606ac0d1819b032615e40f2856f0b0615cc0de81b7036206a40d0819903221614122841508960efc1e1825304b208bc11d82d9025209e40ec825f02a20b340978159039a099c0b082c5026e05a40dd826d02e206d40a28177035e069c0cf8197031e061c0c0857d02f6090c0ba83b9077605b42bf816502ba05522c2c0010016000c0078007002600441ad835d06c60d9408f8121046208dc0928577046a0a7c0c0817b02ea05b40b2815d02aa161414e817f02f205cc0b5816302b6054c0a685870476104c22483790af608bc12181290776097c2c0812f07ce099c11c813704ea09b22c3c0010016000c007801106b60d74176836306ca005c08f81210462))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x4000000000000000040002001000040042000090000020050800410402000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000040002001000040042000090000020050800410402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x15bc0bc817302d60a0411e83890706149c04480b3013a028c286842b0a49160e000800b000e004c20983c304a609142b8829d035e063c0d3819f032d1606000800b0006003c1ad835d074608c411a814d04f609d411d826d06f204dc1178267025204bc12f45738002002c00480150006003c003801300220d6c1ae82ed07fe10041d183e908fa11c408f8121043a08c411a825504b20974095812d04ca04d401d8125024e0b9c0f681e705b6076c16781cf038e06fc11b826b028615cc1b4824f057606c40d481a1033206440c485810476100c20983c306f2094c122822f058e04a40de825f057204bc0d78267034e04dc0cf826d032e05140c7814b053a05440bf815902f205840b9816902d605c40b1828102ee056c11e829302a60e4c121814d0772051c2bf826f079604e4119826904c51606000800b0006003c008835b06ba0e8c118823504f205440ac816102d205c40bb817d0af608bc094825f025e099c09b826d028a09ec0a9815b02c605ac0b9817902fe06140c68195033a06940d682b7037616041db8393048608f414b828302f605d40b645818002002c00480150006003c003801300220d7417582ed05fa0ffc20083a308d211ac23e8471002e0074010811f005a048410e823504aa096412e803b0412083c0918125024e0b9c18e81ed03ce0b6c0ed82cf039e15f412284070812105412982c7058a15c415f81cd035e0b340d381d9033e0b640cb81e5031e0a8c0f58187048e0b940c0829503e607e40bd824302ea0a241dc816d02ca0a0c0ae823d02aa09f40a3826f027209a4131823307960f542bf839d042608fc19484e105f21334191822104a215041f980e10a7203f4079457f8012005400780070026004420b846908d611942388017023e00cc090821d0412049409383990a3a028406580b301b2022404b80b90a5e149c2928227086611142ae457d8002002c001800f00220d7417683a3023e048410e8235024e0a7c2b78181079605ec119817504c605b4134816502720574137815504fa051a2bdc00100160054001800f00220d6c1ae82ed074611a42358465002e047c090821d046208d40958209024a049c1cc83bf048a0a6c14f818d030206540bd819d02ea06940b681ad056e06ec2bc815b02a609ec0a2826d026e099c130823307960e3c2b7817902e605ac140823d07120e0c293808901660274051850d085614922b7c015001e004417e846908ca005c08f8121043a08240928127073205fc14a829d0486063c15283b9032e091c0cf81a7035e15c4129842f0832149429080b901b2032a2bcc0150006003c00883a508d211ac2328017003a007c08f81210412083c092839902c60a0c0b5823d02e60e4c1c48179052a090c1dc851d0142037405980fd011203b407985270a7a14e41c18211095e14622b9c0010016002400a8003001e001c009801107fe10041d2846908d611f42388017003e047c090825504b208240928399047209cc2b981e505b2076416681cd038a15dc0de8211036e06c40d481a1033206442bc823b0ade09ec1df8153048a056c14f8163030205ac0bd817302ea05e40b682950506090c11e83b707720e2428e853901ba03f407945798002002c001800f000e004c1ad835d074608c411a841307860de41298245045e0b1409481bb04be06d409781af04ce069c09b819f04da065c13a818f029a0a740a9817f02b605e40b1817302d515ce000800b00120054001800f000e004c002801106b60d7417582ed07fe1004235846708ca124408f8023006e048412e803b0456048c173831d05e207ac17082e504b607dc0fc820308ba0cdc1a084dd099e015c039807b00ca01dc03e805f00c2019c03c84e509b6135419482150ae613841c684d906260d5427f45778002002c001800f000e004c1ad835d074608c411a81c5037a06dc0d881a9034206640c8857508260f0c1bc8253048a08bc16281290376097c0da812f035e099c0d38137033e09b40cb8275031e053414e815302fe056c0bc816302e605aa2bac00100160054001800f00220e94234846b08ca005c00e811f024208241078125073208ec2b7827b077e054c122815b053e058c0c0816b02f605cc0ba817902da0a541418243047a0edc1dc83890a3a028406e80b301fa022407680f30a4e14f429c8383095e14622b9c0010016002400a8003000a0d6c1ae82e9023e048409182f108ba0cfc19b84cf09ae00fc02a804a8ae3002400a8003001e001c00983ff08020fa4248847d08e2095412c825d00760b9c0f681e705b6076c16781cf058e0b140de81cd05720b3412781d908ba0b6412d82e103c915be000800b00120054001800f000e004c1ad835d07fe10041d183e9092211f42388231046a095412c825d00760b9c0f681e705b6076c16781cf045e04a412f812f04ce04dc136827504fa05540ae816502da05d40bd8181030e063c0cb819f034e06bc0da81bb0ade105412982c5058e07340de82cd0572076412782d908ba0794170825a8adf002c00480150006003c003801300220bf41ff8401082e0e8c23e8471002e047c090800d04aa096412e803b04120494173839903da079c16d81db059e073c0e381bf037206cc0d581a30336064c122850505420a7c03f810d052e0a9c059811d0486091c050811b076e0ee429084190aad) (q (ReplayFast.packedGroup 5 0x4a412f812f0afa099c1228137082a09b412981450ae209ec0d78153034e056c0cf8163032e05ac0c7818703020a540bd824302ea0a241dc816d047e0a0c11e839d0a3a14d405080b3011915de000800b00120054001800f000e004c1ad835d07fe10041d183e9092211f42388231046a095412c825d025604b4132813500760b9c0f681e705b6076c16781cf038e06fc2bc82370ae609ac17782730aee15d40e68191059a06640ec81a105b206a40f281b105c20aec12d845d049d1616000800b00120054001800f000e004c008835b06ba0bb41ff8401074611f42388231046a095412c825d025604b4132813500760b9c0f681e705b6076c16781cf038e06fc0dc81b30356068c0cd81930af208dc13581430292053c0ab83b7071e0e4c1218233047a098413f826702d204dc0b8826d02ee0514149814b02a20564140816b02e605e414a8187031e065c0cf81a7035e06d40dd85830ae208ec129827b082a054c122815b05420a0c14b816d02f605d22bcc0010016002400a8003001e001c009800500220d6c1ae83ff08020e941d183e908fa11c408f8121046208d412a825904ba04ac0968265026a04ec01d812305ce07b40f382db03b60b3c0e781c7037e0d841b382f70472093c13882bb036206a40d08199032206242bc822f0252097c0978267026e04f4139814b02a205640b0816902e205dc0be858502d605cc0bc817f030a06340ca819d034a06b415b81bb0b0608ec13d815302b615bc1db8393048608f414b828302f605d40b6456f8012005400780070026001400882fd07fe1004234846b092211f42388017023e00e4090825504b2097401d820902460494173839903da079c16d856f048a105412982c50ae207340d782cd034e0764169819f05b2065c0f2818f054607ac1708187048e0b9412d8295040a0cfc1a08339048614041dc822d06aa14f412b80f3088203f406e85208adf00040058003001e00441ae82ed0746047c090821d046a049c14f856f03020f2c0bd823302ea098c0b6826902ca04e40ae813f02aa09f413a45858002002c001800f002600441ae82ed0746047c090821d046a049409381630502056c11e81530726053413d8275047604fc20183c302720914134829b04c606341198195079606742bf81a5077206b412182b70526160c0dd45798002002c00a8003001e00441ad835d05da0e8c234846b08ca005c08f8121043a08c411a812b04120494093839906f20efc11d824504f20a7c0a8818102b205ec0b0817502d205b40b8857902ee056c0be8153053609ec0c68273032a04f40ce8137034a099c0d68261056e08cc0dd83cb071e) (ReplayFast.packedGroup 3 0x9ac0a1858504f205440ac816102d205c40bb817d0af605e40b9828702d6058c140815b047a054c13d814504e609b411c813705e6099c11f8261073e0e7411983cb0afd15ee000800b0006003c1d283e902fe06140c68195033a06940d6857b037606d415b81af049e069c1b4819f0472065c2bb818f07860a74122457b8002002c00480150006003c003801300220d6c1ae83ff08020e941d183e908d6119c23e8471002e006c08f8121046208d412a825904ba00ec104812505ce0e640f681e705b6076c16781cf038e06fc2bc82370ae608342c285830aee08e41b482f3049e0aec0d881a9034206640c8857b045e))) (q (ReplayFast.packedGroup 2 0x15ec11d840306f208bc094825f025e099c09b826d028a052c0a8815902c205a40b9828702d6058c140815b047a054c0a68581028e08e413782f3027208fc134839f04c615fc1e582328af700040058003001e00441ad835d05da0e941d1811f024208741188235025604b41328135024a049c2bc82370ae6) (q (ReplayFast.packedGroup 1 0x160c14e81bb031e06d40cb81af034e067a2bcc0010016000c007801300220d6c1ae82ed074a0e8c08f8121043a08c411a8125024e15e411b85730b0a) (ReplayFast.packedGroup 0 0x2002c2bd823b078609142bc817902fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x4000000000000000080002001000040042000090000020050400410402000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000080002001000040042000090000020050400410402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183a1001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x80000000000000000000000000000000800000000000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x47c01880370072048410e82090456048c0928127063a0e642b781d10392123c29980bb01be036407e80c7019603e4284850d0a4208441f983eb07aa08942b48247045a0a940cc81a1035206c415d82c304a20c8c18684fb09a2018c03280588b17002400a80070026004417e840108c6005c08f8121007608240928207073215c412c856f03a2060414b829f0486064415383b90776066412381a1035206c415d81bf038e0b240e78253059e10640ed852105b6032c0f380d905c602ec12d848f0a651626000800b00120054003801300220d6c1ae82ed05fa118422f811f024208c411c812b024a15bc0e88585026a04ec138847908e611c420f841d084211d41278241048a08ec1298279059205440df8159057605840d88169035205c40d0828d033205fc0c8829d053e0a940c08295048e0a3c1218173077605ac0b1815b02a609ec139813d026e04cc2c3823304c2098c133825f046a04a41af822e8b0f00441768017023e048410e8209024a049c1cc83cb07aa149428680b901b2031a2c2c00100160d6c1ae8231025604b40988265025e08d412f835f025208ba2b7c009002a001c00983ff0802118c01d82070ade07742b8825903aa0b440ed825505b612540f382e304b5160e0048015000e004c1ff840108c600ec103857104b21244238825b04aa0b8c16781e705b6076a2c0c0010016002400a8003001e001c009835b07fe118422f8231047215bc0ee841f077e095411782d10252074412f81c90592098c0e081bf04d215cc09c81b3027e06ac13a81a304fa066c0aa819302ba062c0b2829902da05d40bd8291052e09040c483e90322093c0cc82bb034206c40d4457f8002002c0c3829d052a09140bc83c302e608ec0b5827b02c6056c0a945798002002c1ad82310472052c13c8273047604f41bc8137045e099c094812f04bd15d60048015001e001c009801105fa117c08f8121043a048c09281270732104c217823b04f205440ac816102d205c42ba857907720eac22982430afa036405c80c30a4a1194120828d052a0a7c15382470832103c2ac457d85da005c00e801f023e048410e8209041e049c06380c90a12143410883f70a3515e60048015001e0044176845f002e007400f811f006e00e4090821d0412083c1158125024e0e642bc824108d211ac24884650a4a02e406c80c70192033c06b85090a1a08441fb843b0a3614f4116856c8af300441768017003a007c08f8121043a08241078125024e0a340bf829d0af6037407e80e901da1424286821107ee146c1dd85788af70004005801106b60bf400b811f024208c411c8209024a0e64290851d0832091c153829f03020a3c0b9816b02c60a040ad823d02a60e2413d822f04e604a409e825f026e099c09745798016002400a800f000e004c002801105da0bf42008417069a118c00b801f023e00940158121043a003401d8209024a049c10383990ae2096405080cb01ba02cc06c80fd00fe020c0438089012e02e407485050a4a1424286846506fe08441f9821f07aa10ec1eb85130a46091c2498389054a096c0cc82e303420ab40f381a904920b6c0d8834903b606dc2ae82cf0a56073c10b81c7058209441ab8323068e140c277804300aa013a2bac0010016002400a800f000e004c008835b05da0bf4200846308be005c00e811f006e048410e8231047204ac01d8209041e08ac0918125024e081c1cc857104b208cc1308267026e04f4139827b02a6056c0b1816b02e605e40bf829d0aea096c17181e705b6076c16781cf038e06fc2bb82470832103c2bc857b0a42028406580dd0166036407e8083017a030c07680f301f6156422a852508ca0904289828f052211bc2368181052e05d42a5829f048605b41fc843d032205940cc815d034205540d4827d036209d40db826d058208dc1288357060e15b428c853a8af7002400a800f0022117c08f8121024604941cc83b90756090c292829708ca0a3c12045798022005c08f81210412048c0928399017203c406c80fd0196039429084530ab115de00480150006003c230845f054a0a9c0cc829f034206040d4828f0362090415d83e9049d15d60048015001e004417e845f002e047c0908209024a0e6424984910482144c147808303020a5c059829f0486028415383b90a42106412345738012005400380130802118c230803b040e15c412c81b9057a06fc12781c70926073c12d82cf05c6076c0f382da8ae300040058009002a003c003801300220d6c1ae82ed07fe105c230845f002e007400f811f006200dc090821d046208e40958209041e08ac0928127073215bc0ee848308fe11f42258449089a113c240824f0482091411d825304aa0b440e882c9037e0aec0d881a9034206640c8829f03020a3c0b9816b02c6056c0a9827b04e604f409b81330ae2097c094822f06be08d42898267010609840598233013a027c05080ad07960e3c284850d04220fdc21d83d50a360ee429082250ab515c6000800b001e00441ae82ed05fa005c08f8121043a08e41048125024e0e6409782630262099c1198135046a0f2c1c7813b06da09c413c815102b205840b48171051a05fc14a829d04860a941dc83bb048e14cc1ea80bb0a1a0364063456f8012005400380130802118c01d820703de07a40f082dd03ce0964171849704b5) (q (ReplayFast.packedGroup 6 0x15cc13c81b302a206ac0ac81a30502066c0b5819302e60a840bc8297052a0a3c14f824103220fa42c18199049e073c0d081c7035206fc15d81b08afb002400a8007002600441ff846108be08e42b781d10b0a04d409d82710292053c0ab8571076e0e4c121823d04fe05a40b8817705261604122829d031e065c0cf81a7035e0b242be81bf04820a3414a829f032206640d081a903620aec2c7824f08e609522c0c0010016001c009801106ba0bb42b883b7071e090c119841507820f0c12982350b0208ea2b8c0010016002400a800f000e004c008835b06ba0bb417e83ff08020d34231845f002e047c0168031006e048410e8231047200ec104822b024604940938207063a0e642b882590ade07440e481c10b0a04d409d82710b1209542b981b30356068c0cd81930316162c11a857902a205640b0816902e205dc2c6824307720eec2c38241051a05fc2ba8407081210541df83c304a608bc11d82c9025206fc12f858f025e06c413381a9026e068409e819904e6064413d818902a6060c0ad829102c605d40b5816d02e60594147815d030205540c3827d031e0a9413a8197048e04fc0cf8139034e09a40d78263036a08cc0dd83cb07aa0b1428681cd013a03a416680b301fa076404180dd01c20b6428985210a82079424982250882088412d82e305c2079c0f882db04060b4c27d835904ad15d6000800b002600441ad82ed05fa005c08f8121043a08c411c8209024a049c1cc856f03a20914150829d03060a440ba816d0aea094c16481bf0b1e06c40d481a103320644152829f048e0604147817302d6058c140815b047a054c2c8814d08060de413a851d045e04fc06e8129027203f412f826901d2098c11983cb07aa14322bac0010016002400a800f000e004c002801106b60bb417e8401082e118c00b801d023e00b40198035006e048410e800d046208e4095803b0412083c1158125024e081c1cc857104b2161409a813b04e2104c217857504760f2c1c083d3079a15ec11980a101960374080811504c202cc06c80fd02160474133807f0106022404b80c301ea041c08781370a0a144c09e849304e6096c13d82e302a6079c0ad82db02c60a0c0ed816b047a0b3c0b98389039e14a40e38227037e15dc12384190a86151c2ac83d107be088422b855d0aaa08a4259855e8b0f00040058009002a000c0078007002600441ad82ed08c2005c08f8121043a08c411c812b0412049409383990b0a04d409d827108d612441f484650b06093c0e781c7037e0aec0d881a9034206640c881890306161c122829f030205ec0ba816d02ca05740aa857f082615d411d83cb04fa08cc13a8261027e099c09c813704d204f4131827304be09ec0948153045e056c141823d0712149c28e8089016602822bfc00b0026004400b811f02420824092839904a615f40d781a7033e065c0c7829d02fe05e40b9816b050208f42c884030a4e147404480b30141164600580070026004420b8017023e04840068209024a0e642b88557012a046c059811d0142043428e83890a09161e000800b000e004c008835b05da0bf400b811f006e00e4090821d046208e4104822b024e10541df83c304a608bc11d857d025206bc12f81a7025e067c1338197026e063c09e818704e6060413d817b02a605d40ad816d02c605940b5815d02e605540bc827d02fe09d40c2813f054604e4123826904c608cc1e583d50b0e143422280ff02160414084853d0a7208b4257856c8b1b00040058009002a0d6c22f8231047215bc0e882990526163412982c9037e163c0d881a9034206640c88189052e1644120857d035e069c0cf8197031e0a742bf824504e60efc09e822f026e04a4133812f04bd1646000800b06b608c411c828d051e0a540b9829f02d609140b183bf0786056c117823b02a604a413d825f04e604bc09e813704cd163e0048015000e004c200846308c200ec103857104b206dc15d81bd049e0b1c24981cf04b60b3c17181db03ce0b6a2bec009002a000c007846107d2160c12781cf05720b1c0de458d8002002c0048015001e001c009800500220d6c17682fd08be005c08f8121043a08c411c812b0412049409383990b0a04d409d8271082a104c122823b054215d414b83cb070205ec119817504c205b41338165026e057409e815504e609f413d827502a604fc0ad813902c60a0c134816b047a098c0b9825f02f20a3c0948295048208bc14f846b07120a9c29382470112106405980a10a3d162e000800b00120054001800f000e004c002801106b60bb417e841708c2117c08f8121043a08c411c8123024a049c1cc85710b0a04d409d827106da0e541d183e506f60f041af8241049e08ec122822f04f20a84094815104be05640b0816902e20a340bf829d0b160a3c0b9816b02c6056c0a9827b04e604f41358137046e04cc17b826304660f2c2c682430afa0a5406c829f0182030c06282a70aae159c123842f091e106420785588b1b001c009801105da105c00b811f006200dc090821d041208ac0928127073215c41dc83bb0b1a155c04a80b3013a0284056850d0a420f5421d82250ab5163600a80130022005c08f8121043a08240928127073215c4217858d0ace026c05980a1014a148422c85328b1b0004004801500220ba417582ed05fa0d342318017003e) (ReplayFast.packedGroup 1 0x2400a8003001e001c009801107fe118422f82390ade07440e481c10b0a04d409d82710ae20edc1c98243047a1604122857d04a6108420982550476)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x4000000000000000000002005000440082000090000020050000410442000260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000000002005000440082000090000020050000410442000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa5a2c9c2cf039e16322c8c00700261054209824504760a8413d829702a605ec0ad817502da0a0a2c6c009002a001c009840108c6118401d8207058a0b1c0e681bd059a0ae4169824f092611fc12d825905c6079c16d45758002002c00480150006003c0038013000a00441ad835d05d20bb4265803d00ba0ffc230845f023e0484118823900aa0194091804b00ae016c17884cf05ee15cc2c48135027609c41b683a307ca0dec1e0835f0482093c11d8245045e09e4094815104be05640b0816902e20a340bf829d031e065c0cf8575076e10e41c683910726090c26a823d09ae0a0418c816b04ae05cc16a828f03aa0a5c0e882a10392064c0e0819b0b02068c0d981aa8aeb00040058015000e004c008835b05da132c01e83ff0802105c1a68017023e00c401b8121041208ac02a8123024a014c18e83990ae607742ba848308a2114c22a82590b1a095416881d10b1e094c2ab82c9012a038c0df80b301fa0aec05080f7036214842b382b1044a1234125831f09ed163e00a80130022005c08f8121041204941cc8459091e14842b380a10166026a2c6c0150026004417682fd002e047c090821d047208240928127073211e423a8579037e0aec0d881a9034206640c882a5053e091c0c0828f02e605ac0b1815b02a609ec139813d026e04cc131823307960f54292850d017203640634575800e004c1ff8401023e0484092857303ba15d41dc8243052a0a7c0c88199034206a40d882bb037e162c12982c903a20b4412a844f0af209622c5c0070026004417682fd07fe005c08f8121043a08e41048125024e0e642b981dd084210bc12a82d103a207240e08581036606ac0d1819b03260a9c1508247052e103c20c828f0ab205cc061816b01b2058c063815b02a609ec139813d026e04cc131823307960f5428645898002002c1ad835d046204ac096813104ca04bc11a825f06be04a411745878022005c08f8121043a082409281270732103c20c85590a3e030c06c80ca8b0700040058009002a003c003801306b6105c23082310472094c16481bf0b06093c15d81b1035206840cc8191053e0a54146817102d205840ac8151029609cc09e81370b0a08ec2ab827901c609c407e813b01d604d4289813106be04bc117825f02511616000800b06b60d74118837906f608bc11a812904ce04bc12f45838002002c001800f06b60d741188239025604b41f2856f046a073c13282c7026a06f409d81b704e206c40d481a10332064414f8295051a05c40b4816102b205440a5827904e608ec09e8379026e08bc1338129025e097a2c0c009002a11840dc82bd037e093c0e3856f039d15fe000800b00220d6c17e811f024208741188239024e15ec217857d048e0a9c14f8181051e05cc0b581630502056c11e8153071209ec1178273025204f412f813704ce04ba2bec011002e047c090821d041204940938399081e1064290855901960364061457b8016003c0038013082e0034129855701c6046c07e811d01d6043428985050ade0e240e7823d058e0a040de816b036e05cc0d8828f035206040d0829f033206422bbc00b001200540078007002600442008461002e047c090800d041204941cc8473089e093c2898259010603ac2bc80b301fa06fc05080db0576147428281b1071206a411e81a1050206640b5819102e60a7c0c0828e8aeb00040058009002a000c0078007002600441ad840108c2005c08f8121046208e4104812507320e541f2835f049e08bc094825f025e04c409a813b04e209e40a8815902c205a40b8828d02fe0a740c78197033e069c0d782b9037a15d428e80a1019602cc06c809b017614cc1dd848504860a5414f8191033206840d481b1057606fc2bb844f0af209622bbc015000e004c1ff857303ba09542b382d1089a074416482528aeb002400a80070026004417e83ff0802118c00b8021023e048401d8209024a081c1cc857303ba084c2ba82590aee0a7c0c88199034206a40d882bb037e071c0e7857904aa0b4416781d103b6072416482db0382094c0f382bd05c606cc12d81ab090a068c299819b01760a9c06c824701961064290457980120054003801308c600ec10384950842096c12982e30592079c0e882db03b607522bbc001001600441ad82ed099600f4038834d002e047c01880370072048410e8239041208ac02a807702460494093805300d20c741cc8181052a0a3c1218173050e0eec0b5853302c60a0405d80df02b608f406c80fd02a60e7406380cb019e03c413d823f0a4209cc112813d026e04cc1318233079614342158525076614f411684ff09f60e5c17f84de8aeb0004005800700260014008835b05da0bf4265803d00e20ffc20b834d002e047c0138031006e0484104822b00aa01dc091812500a2014c035806d063a0e642b981dd089a113c1298255058e0b440e781d1059e0b2416a81bf057606c40d481a103320644152829f048e0a5412183bb0a6602ec06c80cb0a420894220825706b20d2c18c84fb09ea13cc19083150432139a2b9c009002a001c009840108c600ec10381ef03d2078416e81e704b20b8c24b825a8ae3001c0098187053e063c1228197082a067c12981a7058e06bc0de82b88adf002400a800700260ffc20084630076081c249847f08e6096c12c825505c60b3c0f382db03b5) (ReplayFast.packedGroup 6 0x15e412a82d103a207240e08581036606ac0d1819b032616240a881590b0a08ec2268415085e096412282a10b1e11a424883e908ca096c12782e303ce0b6c0ed82cf039e071c0df82bb036206a40d0819903220a7c2c3857b053a05fc0bc817302d6058c140815b047a054c13d8273027a04dc133812f04c2097c1198129079608bc29283890172147406c80ca8af7063c2bd819f032d161e005801105fa047c090821d001a048c0928127073215d42c8858902a205640b0816902e205dc2c283b908a6090c1498295053a05e41528173048e05ac20784190b0e0a042ac823d01560e24059807f0a09163e000800b00120054003801306b60bf41ff845f023e04841188123024a15cc0ee85910af2095416881d1039207042c081b30356068c0cd858902a205640b0816902e2161411d8241051a05fc14e818f032e067c2c783b908a6090c14b8295051e0a7c0b982a70b1605ac123825f0502161c094823d071208ba2c7c001001600441ad835d05da005c08f8121046208e40958209024a0e642ba82350b2216240a881590b0a08ec2bd81b1036e163c2b781cf038e0b042be829f03020a3c0b9816b02c60a040ad823d02a609ec139813d026e099c097826104be08cc094857f045e03a41c480fd01ba14722bec0010016002400a8003000e004c1ad835d05d60bec17682fd099600f402e83ff08c2117c08f812100aa01940918125009a015c267857303ba16442bc825505a207440e481c10b0206cc0d581a3033606441538199048e06842be82b308a2115c125831f060a13aa2bfc0010016002400a8003000a00441ad835d05d20bac17684cb007a0174230845f002e007c08f8121043a082402a80650246049c0238057099e0bdc2c883cb0a1a14241fb821104a20c34268458f8002002c0078007002600441ae83ff002e047c0908209024a0e642b981dd0aea08d42c8857904aa0b440e881c9038216040d981ab0346066c2c4815102b2161411d858f0a2615fc041851d016602822c1c00700260ffc2b981dd0af2095416881d1059206fc2c1457b8002002c004801500060d6c1ae82eb05f60bb417e84cb007a0174230845f023e048402a8065024604940268057099e16440d482b10342066415282470afa114422b824b063e0c14275459380120054003801307fe117c2b981dd0af2095416881d104a60b240df85930af609022c9c00b00120054001800f000e004c00883ff0802105c2318461002e047c090800d007608240928207073215d42c8857904aa16240a8815902c205a40b881770b0a124423e83e904b609642ab824f05c6025408d81e70166047416d80a1021a076c28282cf039e0b1c0de82b9035e069c0cf8197031e0a740bf829302f2090c0b983b902d61474140838904791616000800b00120054001800f000e004c00883ff0802118c230845f002e047c090803b0412049410383990ae607742c8857904aa0b440e8858902a205640b0816902e205dc2018405082611241e1825304b2091416481bf0b0606c40d481a10332064414f81810b0a0904235849107d2096c12782e303ce0b6c0ed82cf039e0b1c0de82b9035e069c0cf8197031e0a740bf829302f2090c0b983b902d6147414080a1047a02cc04485268b0b00540078011002e047c0908209024a0e642c8858902a205640b0816902e20a3c146857b02e60a54235816b04860a041dc823d0a3a149c05080b30111162611c8589026a04ec138814b04f209cc11d813d026e16122bbc00100160d6c1ae8231047215d411a83bf078608bc11d812904f6097c139812f027a04dc13345838012005423081b7057606f412782c70ade073a2bdc0010016003c003801300220d6c1ae82ed05fa0ffc00b811f0242087411882390412049409383990ae607742ba82350b2215e412a82d103a215ec201844906f216142c1822f026e090c094813d0772097c139851d0296028406e8151016603f40ac808301d2058428981690ade05c40e7828d058e05fc0de829d036e06c40d481a103320644152829f048e0604147817302d6058c0ad8153029a09d409f813904d2098c11983cb07aa14322bdc00b00120054007801108c2005c08f8121001a08e410481250732162409a813b04e215d42c8823b04f205440ac816102d205c4146857b08fe093c28982bb010603ac0d880b301fa06a405080db034214140cc8191053e060414a828f048605cc1dc816b0a3a0a041c4823c8af7001c009801107fe105c00b811f0242082409283990ae607742ba85910af2095416881d10b06155c2bd8243012a0ee405980a10a3915e60048015000e004c200846108be047c0908239024a162409a813b04e215d42c8847308e2113c20f841d049e090412c8245047615e413c81bf02a20aec0ac81b102c215dc0d48169077206840b8824303320a340c8829f05291646000800b00120054001800700260014008835b06ba0ba417684cb007a01741ff846108be047c0908231047204ac02a80650246012c02b805b05e2133c17b85730aea08d41db838f08720e341c88393048608cc26a823d04c2135c1338319026e095c09e82d504e607540a581d102a207240ac81c1050216040b581b302e606ac0bc81a3052a066c0c38193031e065c0cf81a7035e06d40dd859104a6164c12a8471083e0904122828f0542)) (q (ReplayFast.packedGroup 4 0x15e412a8585047615cc1298583036206a40d08199032206240c18593080e10241df8577045e054c094815b04be058c0b581730afe0904148828f02ea06040b6818702ca063c152815d032e091c0aa819f04fa069c13a81af027e06d409c81bb04d2098c11983cb07aa143404e80e9016603f404180dd01c2144c29085410ade08942208221039e13ec2c6835904ad15fe000800b00120054001800f000e004c008835b06ba0bb417e83ff0802118c2308017023e00dc01c8121043a08c411c803b041208ac0928127040e0e642ba82350b2215e412a8585047615cc1298583036206a40d081990322164c203840908960efc2bb8259045e054c094815b04be058c0b5817302f205fc0c2818d032a06740d281ad08d211ac24883e908ca096c12782e3056e079c16d81db059e073c1638571037a0afc0c08295057205ec12181af02ea069c0b6819f02ca0a0c0cb815d047a0a8c0aa824704fa09d409f813904d2098c11983cb07aa15fc04e80c701d203fc05980d901fa042c04480b901ba038408281090a5a149429085410a7a14e422384b1045a15b22c9c5730b2609122b9c0010016002400a8003001e001c009801106b60d7417683ff0802118c2308017023e048410e8231047204ac01d8209024a049c10383990ae607742ba82350b22) (q (ReplayFast.packedGroup 2 0x9640a9815b02c605ac0b981790aea0ee41218297052a0a3c120849107d2096c12782e30ae2079c0e782db03b60b3a2bac0010016002400a800f000e004c008835b06ba0bb417e84cb007a0ffc1a6845f002e047c0168031006e048410e8231047208241158055024604940938053063a0e642ba82350b22) (ReplayFast.packedGroup 1 0x9002a000c007800700260ffc200846308c2117c08f812100760494103857904aa15cc1298583036206a40d08199032206242c9844b0aee))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x4000000000000000000002005000440082000090000020050000410442008260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000000002005000440082000090000020050000410442008260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x15c40e881c70592073c12982cf084209522bbc1b9036606ac0d1819b032615da2b7c0010016002400a8003001e001c009800500220d6c17482eb05da0bf41ff840108c2117c00b801f023e00bc090821d046208e41048123024a049c1cc857304b2101c2058415083e0efc1e1825304aa08bc11d82cf0252073c12f82c7025e06f413381b7026e06c409e81a904e6068413d819902a606440ad818902c6060c0b5817302f205fc0c2818d032a06740d281ad0ade090423483e908ca093c15c82b7035e06ec0d382c5033e0aa40e68197059a063c15181d905a6061c12382d903020a540f2817b04860b840ba83b7077207c40b681f504020594141815d047a055413e8275027e09b409c823704d20bdc131823307960f541e78249069215ec2bc8525044602e426880d90422031c287457b800a004408f8121043a049c211844504ae0d64192831509e915be0048015001e001c009800500220bb417e840108c2047c090821d04720494093857304b20a44147817503020a5c0b6818704860594141818f054a0edc1dc83bb02ba08f40cb824702aa067c155827d034e09d40d7813f036a0ae409c81bb049e09a4162846f04c6073411982cd07960f541e781d905a6092416c834903ca0b840f882010af2108c222825706b20c9418a84f48af3004400b811f024208741048125024e0e642a580bd0222036408e80cb022e14741c585248aef002c0048015001e001c009846108be003412282a1030615dc2398471083a093c289824104760aec0758279036203f40a881a901b605640d08505033215d40c8816b053e05cc0c0828e8aef002c00480150006003c003801300220bf41ff8401069a118422f8017023e00b401b8121043a08e4104822b02460494093831d073215cc12c8255059e073c2bb8199034206a40d881b7057606f412781c5058e0fa40e6825304820b34209842f05220764169823b02ea0b6413c816d03ca05440b282e102b205740f88155040609f413a813f027209a42bc837d078a15d40b58173051e060414b829f04860a9c1db83b9048e147420784190196045406c811d0186043c2ac85450a861144110843d09fa0d6412b45798002002c008835b05da0bf400b811f024200341188239041204941cc822f0a0a04a403f825f016604bc13180a104ce08cc09b838f027a09cc13d815302b6058c0b58173051e060414b829f04860a9c1dc8247083214822bbc0010016002400a8003001e001c009835b05da118422f82310472064414f818102f605d40b6816502ba05542bb822f0252097c0978267026e04f4139814b02a205640b0816902e205dc0be829b031a06542bc823304c609a409c813f04ea053413e81530476056c209816304a605ac1638173037a05e4147817f04820a741f4818f049e065c15c819f035e069a2bcc00b00120054003801300220bb417e8417069a117c00b801f023e0094090821d04720824092812707320f2c1c7857902e605ac0b1828102b608f40a983cf029a09ec13a823b04da100c2028413046e094c16381bd036e06c40d4856f04820a340bf8295053a090c0c782a507720eec0cb82470a3a067c15583d50142032c06e81a7049202cc06c80fd035e0d240448097017203a40da85250a1e0afc222821107e61574128852f06ae0c8c1868347042e13c4281804f00aa010a2b7c009002a000c00780070026004420b8461002e047c0908209024a0e64234846b07d2093c15c81af034e067c15481970492063c1a4829d0526090c1dc851d0142032c06e80b301b203f40448097017203cc297856f0a7a12dc2ae45798016002400a8003001e001c009801108c2117c08f8121043a00340928127073205e4147817f04820a7423483e908ca063c1278197033e069c0d782b9037a0b1c1298413085e1414292807f0166028a2bbc0010016002400a800f000e004c008841708be005c00e801f023e048410e8209041e049409383990ae60df41bc823b04f205440ac857502d605cc0bc828f052a0904121846908d611941db83b90a3a028406580dd0166036407e8095017203b407985570a7a14e421784af042214941e585188aeb0004005835b05da08c411c812b02c60a040ad823d02a60e0c13d823304e6098409e813704cd15ce000800b00120054007800700260d6c1ae82ed08c2117c0068231047204ac096857103a2120c24b847f08fa112c224844d0902093c12082450476094c16481bf057606c40d481a10332064414f8181051e05cc0b5816302b6054c13d8273027a04dc0998573046a144c132826701d604d413080fd027608cc06d82710a0a09e41c18151047a0a040ac45738002002c007801106b60bb417e8017023e00dc090821d046208e4104822b024a049c1cc836d06be08bc094825f025e098c0988233026a0f2c1c7813b04e209e40a8815902c20a040b4823d02e20a340bf8295053a090c0c782a507720eec0cb82470a66067c1ea80bb034e03640d780c70196033c06b82b90a1e147429082c107e60ec422082510a7a0d5c2b6457180120054003801307fe1004231803b040e07540ed857104b2125c227825b04aa0b8c16881e703c207722b8c009002a001c00983ff08c600ec10381ef03d20b7416d81dd03ce0b441718255092a096a2b7c015001e004408f8121024a0e6423484650a49) (ReplayFast.packedGroup 5 0x82409283990ae207440e481c10aee124c2488485049e090415e81b30356068c0cd81930ade09141508183052205d40b6816502ba05541328135027609c42bc836d072a0dec1af823b045e09f4094827504be04fc097813904ce09a409b8263027a08cc139838f04f6054c0ad816302d605cc1478181052e0a7c1218191054e0ee40cc8247034206a40d882bb037e0b24129848f083214cc29080bb01b2032a2bcc0010016002400a800f0022118422f8017023e04841048125073215c40e881c9038215dc2498491049e090415e81b30356068c0cd81930ade09141508513010603ac05980fd0142036c2bc837d06f208ec13c815102b215d40b58173051e0a5c12183b7077214722bcc0010016002400a8007002600441ad846108be005c08f8121001a08c411c8209024a0e642b881d10aee124c248824f048215bc122822f0a0a04a4201841304be094c09782c904ce06fc09b82bb027a06c413981a9029606840a8819902b206440b0829f02d205c4146829504860edc1dc851c8adf00040058009002a003c003801300220d6c1ae82ed08c2117c00b811f0242087411882390412049409383990ae207442bb849309221214244824f048210541df83c10786094c11782350a2608ec1648129010606fc12f80b3057604bc05080a30362099c0d48137034204f40cc8273032209ec0c481530306056c148816302ea05ac0b6817302ca0a0c147815d047a0a5c0aa8393048609f41dc82750a3a04fc1c581390a4a09a41e58263046515de000800b00120054003801306ba1004231803b040e15cc12c825b05c6079c16d81db0af606fc2bb83c10ade08d22bbc0010016002400a8003001e004c008835b06ba0bb417e846108be005c08f8037024208741188239041208ac0928127073209142bb823507460f941bd835f0482093c11d822f057604a40d8825f035204bc0d08131033204d40c8813b053e09c40c08279051e05440b9815902d605840b1828102d2056c11e817102a60e4c146827b02fe0a54139829d048604f40c782a507720eec09b8197048e04cc0cf8263034e08cc0d783cb07aa0ae40de82c10af211e423a85250172036406380cb019e035c287851d0a420fcc1d8844104a214f41ab856c8af30054003801300220ffc00b811f0242082409283990ae609542b382cf0136073c05982c70142094c20c85208aef00040058009002a000c007835b08c2117c1188239025604b41328135027609c42bb83a307ca0dec1af8241049e08ec11782bb025206c412f81a9025e06841338199026e064409e829f04e6060413d828f02a605cc0ad816b02c515ee003801307fe)) (q (ReplayFast.packedGroup 4 0x90c14a8297053e0a3c0c882a702e60664123816b0342058c14081a902b608f40d88153057609ec0df8273059204f41298137081e1064099855904c6030c072823301b203f41e580cb01e2147c1c585248ae700040058009002a001c009801106b60d7417682fd082e117c00b811f0242087411882390412049409383990ae615dc24a8491090a1224120856f048a15e411a837b06be08ec117812904be04bc0988135027609c413c815102b205840b48171051a05fc14e857b034206640c882a5053e091c0c0828f02e605ac0b1828102b608f40a9827b04e604f409b813304c608cc1e585750aae025405980a1014614741c585248aeb0004005800f00220d7400b811f0242082409283990aee12142bc823506da0e5424784190a66148405d80d9019515ee000800b001200540078007002600441ae8401069a118400b811f005a00c401b8121007608241158123024a081c18e839903de07a42b881d1039207042b9825905ba15dc2498485049e0af40d98579046a0db41ca83d903520acc0d882bb037e0b242bd825303b60b5424782db0a66079c05d811903da036408e81f10196044c1018521044a110c20d825706b213ec110831f0a9e092a2bcc0010016002400a800f00220d6c17682fd08c2117c00b811f024208c411c812b025a) (ReplayFast.packedGroup 3 0x2002c004801500220d6c1ae846108be08c411c857103a207240e08577092612441278241057a06cc0d581a30336064c2b78245054215e411a837b06be08ec117812904be04bc0988135027609c413c815102b215cc1db8393048608f414b8281051e05cc0b545738002002c004801500220d6c1ae82ed05fa118422f8017023e048410e8231047208240918125024e0e642b881d1039207042bb849309221214244824f04820af40d981ab0346066c0c9856f048a0a842bc823506f60d7c11d822f0252097c0978131026a04ec138827902a205640b0816902e20a342b983b908a6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x4000000000000000000002005000840082000090000020050000410442000260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000000002005000840082000090000020050000410442000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190415)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x800000000000000000000000000000008000 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc0078007002600441ad82ed06c20ffc2318231046e04ac01d82070ae604d413581430aee09542bd825b05c6079c16d81db059e073c0e381bf037206cc0d581a30336064c150857f082608ec13c815102b205840b481710b060edc1c78393048608cc11e829704c205ec1338175026e05b41368283028a056c0a9827a8b07000400580150006003c008835b05da0d841b2811f024208740068231046e04ac09281270732160c05080cb01ba02cc06c80fd00fe022404b80b9018603a407680f301ea14142c2829f030216240bc828d02e609040b5846908ca058c292815b0796054c119827b04c20514133826d026d162600a8003001e00441b2801d003e047c090821d041e0494093839902fe0a5414e824307720eec2c3816b02e60a3c120846b08ca14f429c8525095e08441e585188b0f00040058003001e001c009801106b60bb417e8361082e0d3400b801f023e00940158121043a08c411b812b0412049c2bb81630502056c11e8153071209ec0a2826d026e099c130823307960e0c284850d04220fcc10f843b07ae0f5412382a50332068415681a9049206c41a28349036e1574160852b04a2085c1ab83230a0613bc0218055009d1616000800700260bac17d82fd07fe0d3408f80370072048410e822b02460494093831d0aee09540c882a70332091c0d084190af206a4159845108ae06c412581b7063e06f416081c5039a0b340ec82d305b2079417081f103fa080c27584f709fa0c3c192822d04a2095c21f855e8b07002c001800f00220bf41b28369002e047c090800d0412048c09283990b060a7c0c882a70332091c0d084190352148428f81b10772114c15d82430af2093c14b80ab07d202cc120807f051e14140b9838902d60a0411e45838002002c001800f00220d6c1b08365002e047c0908231046e082409283990302160c120828f051a05cc14a816b0486058c14083b902b608f428e8153071209ec1178145025209b412f813704ce04ba2c1c00100160054001800f00220d6c176836106d2047c090821d046208dc0958125024e0e64234846b07d2119412782bb036206a40d081990b0205e40b9816b02c60a040ad823d02a609ec0a2826d026e099c097826104be08cc09483cb045e14941c483830146149c05980888b03004417e8017023e04841048125073205fc14a829d04860a941dc8247083214822bfc00100160054001800f000e004c008835b05fa0d841b28417002e047c01b8039024208c411b8209045604941cc8573026a09ac0a1857704a60b1c0de81b7036206a40d0819903220a7c0c0857f04be04a411783790476155c13c809502a202cc0ac80a1014e02c40b0816902e205dc2be8243076e0ee41dd851d0a420e2411e828102d605cc0bc828f02fe090414e846b054a14f429c8247045a12bc220856c8aff002c001800f00260044176836106ca0da400b811f0242087411b8209024a049c1cc812f04ce04dc1368145029605440ac816102d205c40bb857d04860edc1dc83bb0afe05fc14e818f032e067c0d381af0572093c1f48241051e05cc0b5816302b6054c0a6827b028e08ec1378403080a04e428e82690196098c06c823301720f2c292457f80160054001800f00260044176836106ca005c08f8121043a08dc1048125024e0e640bc828d02e609040b5846502c6056c0a9814d04f6051c11d826f080604e428e82690196098c06c823301720f2c292457d8006003c1b2836905260a5414e828d031e09040cb83e9033e093c0d382b9035d15ee000800b00120054001800f000e004c008835b06c20d941b48017023e04840068231046e082409283990926124412782410a260af404180eb036602cc07e81ab014202ac06d80e30346066c2bd822f0a0a04a4201841304be094c09782c904ce06fc09b82bb04da06c40a281a9029606840a8819902b206440b0829f02d205c4146829504860edc1dc851c8af700040058003001e001c009801105fa0d8420b8017023e048411b8209024a0e642b9813504d6050c2bb83790476155c13c848f02a205640b0816902e20a342bc8247054e0a7c0c08295051e090c0b983b7077205ac28e8281071208f22bcc011023e048410e8125024e0e6420784190ab115de000800b00120054001800f000e004c008835b05fa0d841b283690802118c00b811f024208c411b803b0412049410383990ae604d4135814308f212542398471089e107c20e842108ea096c127824104b2091411d825305c609e40f3815105b605640ed816103aa05a40e8817105920a340df817f05760a740d8818f0352065c0d0819f0332069c0c882a5035e0a7c12382b903020a540de82c1051e090c1638173076e0ee41dd81cf02d6074c0b1828103b2056c11e82d902a6079413d82e1028a07c41368203026e04cc2ba825f025208bc1c4835f0a3a144c05080b3010515d6000800b001e00441ae82ed069a005c08f8031006e048410e82090456048c0928127063a0e64097826304ce08cc11a83cb07aa0db41ca8525017203c406c80fd018e032c06f850f0a4214cc1f9822508a2094427f834f09ed15ce000800b06b60d74118812b025a04c4132812f046a097c1af8129045d15c6003801308020b4416781d103b60b2416d8253089a09622b7c00700260ffc20a841f04a6095416382cf039d) (q (ReplayFast.packedGroup 6 0xdb41ca83a306f60f04120823b048a09e40a8815902c205a40b8828d091e160429980cb01b202ea2b8c00b001e001c009801107fe0d3400b8021023e04841048123024a0c741cc857704aa15ec1b683950b0e077416881d1038e0b240e782530ae2123c0f3853303da02ec0f880d903f2032c28e8213073a08fc1a182f309c115e600480150006003c003801300220bb417e836907fe118c00b811f0242087401d8209024a049c10383990aee09542bd83e5049e161c0ee82d103a207240e082bd036606ac0d1819b03220a9c0cc824703420f540d481b1057606fc0e382c9039e094c2b8842f0832079c171825b090a123c2bc80c301ca036407e80c7019603c4286851f071614922c1c0010016002400a8003001e001c009801105fa0da41ff8463002e047c090821d007608240928127040e0e642bb82550af60f941e0824f048a161c0ee82d103a207240e082bd036606ac0d1819b03260a840c08297053e090c0c882a70772066412381a1035206c415d81bf038e0b240e782530ae210bc20c81e70a420b8c065825b01b2123c06185788b0f002400a800700261004231803b040e07bc0f481e105ba079c12c82e3092e096a2bdc0010016002400a8003001e001c009801106ba0d841b2836907fe118c00682370076081c2b9813504d6050c2bb8255046a15ec24b847f08fa112c224844d04b6093c1208513048a08ec12982e3010602dc075827903ce02cc06c80fd02a2078404e80cd01a6036c0ac81dd0a0a0584168816903a205c40e482c9051a07040df817f057a0aec14e81b3036206ac0d481a10332064414f8181052a0a3c1218173076e05ac2c3457b8002002c001800f000e004c008835b06c20d941ff8401046208dc01d820703de07a42bb825504b20b740ee82d103a207240e0857b080e1024205840d082a0efc1e18253045e08ec1648129037e097c0dc812f0366099c0d58137034609b40cd8145032609ec0c5815302b6058c0b5817302f205fc0c2818d032a06740d281ad0b060edc1c98243047a0a6414a8283030e05b40c78175032e0a440cf8241034e15f40d7458380120054001800f000e004c00882ed05fa0d841b2836907fe118c00b811f006e00e4090821d046e00ec104822b024a049c10383990aee09542c1818703020a540bd828f048605d412083b9077605b4235849107d211942be816504b6093c0d7815d05c60adc0d382af02aa079c0dd819f04fa0b6c1628197028e0734151826f059a091c09c81d905a609a416c826303ca08cc17083cb07aa07c4101857f0a4a02e406c80c70196033c06b850f0a4214f41f98441045a15b22bfc01105fa0d3400b811f005a00dc090821d041208ac0918125024e0c74222842d04ae0d6419284ff09f611441938221049615042a980d101b202fa2c1c009002a000c00780070026004417e836507fe0d342318017023e00b401b8121043a08241158123024a049c18e857704aa063c0cb819f034e06bc0da81bb058a073416681d905b207942be8241051e160c2bf81e7088a1224215842d05b6096c0ed82d305c215bc12b81f1037a0d641928203036e13fc27d81b108a20c9c11081a90562092c0d08553033202fc15280d9048e03442a0457d80120054001800f06d2118c01d820709220fa412d824f05c60ae40f381bd05b6076c2b7457f802a000c007801105da0bf41b0836506d2005c08f8121043a08dc1048125024e0e64120858303ce0b6c0ed856f037a06dc15c81b1049e06a423781a1033206441528189048e060c14b8291048605d41dc83bb02da0594141815d047a055413e814704de04e4134826304660f2c1ea854b017a044406c811d018e032c08b850d0a3a0e2c292458380120054001800f00220da41a68463002e008408f8121007608240918125040e0c741cc81ed05c607c412d81f90926093c28982bb010606c405981a9014206840cc81910312060c14b8291048605d414483b902da14741418213047a0e7411f834305e613822bdc0010016002400a8003001e001c009800500220d6c176836106ca0ffc20b8463002e007c08f8033024208741188237007608240928127040e0e642bb8255048a15ec213842508521114244842b085e096c12982e303ce0b6c0ed82cf039e0b1c0de81b7036206a40d0819903220a7c0c0817b02ea05b42c1817302d6058c0ad8153029a051c137813904d215fc11d840306f208bc094825f025e098c1338233026e09b40a2814b02a205640b0828102d208f40b881770afa090c1dc851d0142037405980fd0112025c074850f0a1a08441f983cf0b0a065c0c7829d02fe0a34120846b0a5e089c2ae4585800e004c20b834d004a15dc0cf82ab034e09240d78345069206d42ae82bf0a5e094410b835706460c2c28184ef00860154027457f8002002c001800f06b60d8408f8121046208dc0928573026a09ac0a1827904f605440a2815904da058409b816904ce05c409781770afa097c1218129077215fc11745838006003c1b2836902f20a3c0bf8241053a0fa40c7824f032e0ae40cf81af034d15fe000800b0006003c003801300220d6c1768361082e005c08f8121046208dc0958209024a0e642bb83790aae0254059809d014214741c4837d047a1434141823302b609840a9826704f604dc0a2826c8af700040058009002a) (ReplayFast.packedGroup 4 0x73c0df82cf0576076c16a81b103be0b6c12b82b103ca09641ac832505c2120c0f885330406046427f84fb023a0c9c11081130aa2092a2b8c00b00120054001800f000e004c0088463002e047c090803b0412049410383990aee15ec1b6839507460f942b8825b05c6079c2ba8253089a159c04d80b30142029429084590a6515d6000800b002a000c0078007002600441ad82ed05fa0d841b2836907fe100400b811f0242087411882370412049409383990ae604d413581430aee09542bd836d072a0e8c1f2837b07820d7c120824f0476091411782790252054412f815902c205a40b8828d02fe0a740c78197033e069c0d782b9037a161c0ee82d103a20b1c16481cf037e0b0416782bb03b606c40ef82db0352079412c81a105c2120c0cc81f10a660a9410180bb048e15d406c83d5018e032c286838b0a3915c6000800b00120054001800f000e004c00882ed05fa0d841b28369082e005c08f8121043a08dc1048125024e0e642b9813504d6050c2bb857b07460f941bd83c10482093c11d824504f205440ac816102d205c4146817f053a125c2b881bf057606c40d481a103320a9412383d50b02155c04a80b3013a0284051850d0a3a0e2c29245818002002c001800f00220d841b2811f024208dc09283990ae604d413581430af6))) (q (ReplayFast.packedGroup 3 0xaf40d981ab0346066c0c982a10b060edc1c98243047a0a5c140828f02e605aa2c1c0010016002400a8003001e001c009801106b60bb41b0836506d20ffc200834d08c6047c0168037024208741188237007608ac0918125024e081c18e83990ae604d413581430aee09542bd836d072a0f641d183e506f60f041af8241049e08ec122822f04f204a40a8825f02b205840b48171051a05fc14e818f032e067c0d381af057206f42c381dd05a207442c1828f02e60a1c0b581630502056c11e815304f6051413681370266098c11983cb0af20a7c14a824307720eec2b88445091210b4217825b04a60b8c16382c903ce) (q (ReplayFast.packedGroup 1 0x1c009801106c20d941b483ff046e15cc09a826b028615dc12a857b07460f941bd83c10482093c11d824504f205440ac858703ba0b440e881c90382) (ReplayFast.packedGroup 0 0x40058003001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x4000000000000000000002005000040082000090000020050000410482000260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000000002005000040082000090000020050000410482000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x49409383990aea028406580dd0166036407e8089012e026c05c80e90af208bc094825f025e099c09b813d028609e411d8405083a159c24284890a4915e6000800b002a000c007800700260d6c1ae82ed082e0dcc00b811f0066048410e8231046a04ac0968265026a04ec0a08209024e0de41b7823b0a12143413b83af08760f5c0a7815704fe08f41c485270a5611d4113855c8aff00040058003001e0d6c1ae8373046208d4095826104c6099c12f8137025204f4117814306f209e411d457b8002002c001800f00260014008835b06ba0bb41b98017023e048410e8231046a0824092812707320ee41dd857b045e04a412f812f04ce04dc09e81430afe0f2c1c0823304c609a409c813f028a052c13d81510476056420182810a3a08f405080dd077a02cc07e808901e6149c1ba85388aff00040058003001e004c008835d05da0dcc00b811f024208d41048125073215fc0a88159050208f41de85790a3a100c11d827b028a04fc09c826904c608cc1da83870a721424082810b01fd15e6000800b002a000c007801300220d741768373074a0f9c08f8121046a04941cc85750142032c06e80b301b203f404d80b901e615e429c853d0ace0ed425f82330a4a098c2028269047604e413d8145027d15fe000800b002a000c0078007002600441ae82ed06e60e941f38017023e048411a8209024a0e642ba814b04f2051411d813f0806101420e81390a3a09a405080cb01ba098c05980d901fa08cc04d80b901e60ed42b38525097e14ea2bdc00100160054001800f000a00441ad835d05da0dcc1d283e7002e047c090821d046208d40958209024a049c1cc857506f20efc11d857b047a0a040ac815104f2050c09e813704ce098411983cb06de0ed4284809d018e03fc05980d90216021c04d80b9020a14ec2bc8567097e14941bf85228af300540098011023e0484092839908f211d4292457b80020054001800f000e004c002801105d6105c1a68373074a0f9c00b801d023e008c0198037024208740068209041e08ac0918125024e0e642ba838507120ef428e80a10196037405980d901fa0204044808b011a025404b8099013602d405d80bd01e6149c295853d0a72109c23a8381044e0ddc2b385570a0e130425d84bd0aba10dc1f084350aca152c20885110a660e6c29882150a6d15d6000800b00120054001800f000e004c002801106b60d7417683ff08c6118422f8373074a0f9c08f8121043a08c411a8241049e04ac0968265026a04ec0a081270ae60774241849708961124226844f0902096c122823b04a6095413b82d1029e07440ab82c902be06fc0b382bb02de06c414581a9034206640c8829f03020a3c0b9816b02c6056c0a9827b028a04fc09c82690aea15f42bd83cb070208cc1308267026e04f40a1827902a205640b082810af205a411e80a102e20e141c480b3051a022414a8527077a090a2bec009002a000c007801108be0e9412083b70726090c11e829504fe0a340b881688af7000400480150006003c002801105d60bf422f8373074a0f9c00b801d023e00a401b80390242087400682410412083c1158125024e0e642bd80b301020224048857d028609e40a8815902c20a042bc8169047a032c06e811502e20e141c480d901fa047414680b5017602f407980fb021e05fc14a829d04860a941dc83bb077a091c299852b0a4e14f429c8511084e08b41bb84af07b6141c2b683d1088212d42a383ed0a96086c2a4457d8002002c00480150006003c002801106b60d7417582ed05fa117c1b983a5002e007408f80370072048410e800d046208d4120812b025a099409a8209041e08ac0918125024e0e6409e826b026e08dc13382f704c208cc1b78577018e03a407f80d901fa042c05a80bb01ba038408281090afa090c1dc83bb076a147429985210a760e241e38511045a08f413f816902e20a340bf829d054a091c1ea844107b615b41fd85408afb000400480150006003c002801105d20bac17e834d08c2117c1d283e7002e047c018803702420874120824f041208ac0918125024e0c741cc857305260a5414e828d031e0a940b88197048e05a40cf827f034e08f40d783890572147c0de822508820b1c0e782cf03b60b540ef825703ca0d641a5831905c207c40fa8201040613d427d83c9060213422bdc0010016000c007835b06ba0bb41b98231046a04ac04e80a10af205640a88279028604f409b826704c208cc1b785768af3002400a8003001e004422f83a5002e047c0908241041204941cc8161050205a411e817107120a3428e82950772090a2bbc2ed05fa005c08f8121043a0824093850d0a120f541da824704860a9414e82928aeb00040058009002a000c007801106b60d74176845f06e60e9400b811f024208740068231046a09041048127045e1414094807f04be02cc0978263013a099c119813707960e3c09e814304f205440ac8161050205a411e8171070e0a342848295076a090a2b9c009002a001c009840108c600ec10381ef03d2078416e81e704b20b8c24b825a8ae3001c00983ff080200ec10381ef03d2105420f844b04a6095412c82c905ba07440ee82d08adf002c00a8003001e001c009801106e60e941f3811f0242003409283990142032c05980d900fe026c05c85050a4a107c22584850acd) (q (ReplayFast.packedGroup 6 0x32c29183890a3d15e6000800b00120054001800f000e004c008840108c611841f3811f02420874127803b024a049c10383990aea09642bc8589077e091414f8191033206840d481b1057606fc0e382c9039e094c167842f0832103c0ed82db03ce0b8c12d8485091e14942ac80f101fa03922c4c0010016002400a8003001e00441ad835d08be0dcc1d283e7023e04841188235048204942ba822f0252097c1318269027204fc0a2827b02a6056c0b1816b02e60a3c2c483bb090a090c2b3858301ee03f406d45898016002400a8003001e001c00980050022100420b846308c2117c1d283e7002e047c015803102420874120824f007608240928127040e0e642b9857504b21624204840b082a15c412981bf058e0aec0e781b1059e06a40ed82d503420b6c0cc81e7032207b4171818903e2096c0c182970402122414882430a4a15bc0ba83b9014602e40b68521016603641418225088202240498097019e08f412b83bd06b20d2c18c852d0afe13d42ae83ef043e0c542a6458980160054001800f000e004c008841706e60e941f3811f0242003409283990aea141403f80db021a02cc07e811d014603dc08d85250ace122c2ab4579801e0dd41d685788b0f00040058009002a000c0078007002611841f3824f08260f0c129824505920a7c0df8191057606640d881a9034115e600a8003001e00441d283e7023e048410e8125024e0e642ba823b04f205440ac85790166028405180a70b0e1624121858301b603f407b8567090a122429245898022047c090812507720eec29c45878002002c00480150006003c008845f074a005c08f8121048208240928399077e0e141be8245047a14741508281077205ac1218173052e0a3a2bcc00100160054001800f000e004c0088417074a0f9c00b811f024208741048125024e0e642ba807f012a026c2b384850912149405c80d90196033c2bf82430b060efc1be85570832147a2c1c0010016002400a8003001e0d6c1ae846108be0dcc1d283e7001a08c411a8241049e08bc28281290ae2097c0df8263057609a40d88139035204fc0d08145033209ec0c881530312056c14b8163051e05cc0b5457f823e048409283b90a7116062bf85808b0b002400a8003001e001c009840108c611841f3824f0076081c2ba8259092a107c210825b048a094c171829f03ce064416d819903b606840ea81a903a206c416481bf0575160600480150006003c003801305da0bf41ff846107ce005c08f8121043a093c10481270ae6077412a82d103a207240e082bd036606ac0d1819b0aee091c1ea85810a1a0dd42874581802a000c0078011074a0f9c08f8121043a049409383990aea027406380b301b2026c05c8567090a1224292457f8016002400a8003001e001c009800500220bb417e83ff08c20f9c00b811f024208741278209024e15cc0ee842708ea10141bf825505a207440e481c1057a06cc0d581a3033615fc2c080b3013a15dc12383d50a1a0dd4287457780120054001800f08c20f9c12782a5054e066414f81a1048a06a42b881b1037e0aea2c0c00b00120054001800f000e004c17682fd08020d342308373074a0f9c00b811f005a00c401b8121043a003412782090456048c093831d0aea096403f8087013614142918567080e102420584150ae20e1c12981bf05820b1c15d81cf03620b3c0d481db03420b6c0cc81e7054a07b412381f107aa080c28680c701d2036407e80bd01c2152c2a18541090e0894110825106ae13ea2bfc00100160054001800f000e004c00882ed05fa105c1d283e7002e047c090821d0412049409383990aea0efc1b78245053e0a9c12383d50a1a027406380b301b2025404d80c30aae159c2478419081e15622bdc0010016002400a8003001e001c009800500220d6c1ae82ed07fe105c22f8373074a005c08f8031024208741188235048204ac0968265026a04ec0a082090246049409383990aea0604147817302d6058c0ad81530af6090c14a828d02e205a40b0815902a2052c0a2813f027209a42bf8233079616042bb8143027a09ac09b823704ce0bdc097825f025208bc1bc83bf06de08ec1228277029e055c0af827f02ce08f40b783890516147428f82930756089414e858508ea09542c18557012a030405980d9013a033406985788b07000400480150006003c0038013000a0ba417582fd08020d3423083e7023e00dc090821d049e08ac0918127063a15cc2ba82590886106412382a5033206840d481b1057606fc0e381cf059e076c16a82db04ae079c1ac834b063207b40f881f50402080c27a84fb07920c042684585802a004c2c280b30112160c23d85288b0b00441768017023e048410e8209024a049c1cc809d0146143421585248b07001c0098011082e047c0908125073215d40448095012e155c2bc8431018e149406c80b88aef00040058009002a000c0078007002600441ff846108be0e941f38017023e048410e8241049e08240918125024e0e642b981dd0aea052413c814f0476055c2018405082610741e1815f04fe14741298255048a059c11e83ab05a205bc1c381d105160b240df82bb036206a40d081990aee027406380b301b2026c05c8567091214922c0c00100160054001800f000e004c008835b06ba0dcc1d283e7023e048410e8231046a) (ReplayFast.packedGroup 5 0x40058009002a000c0078007002600441ad835d05da0ffc230845f06e60e941f38231046a0904127812b0ae607742ba83b7071e0e4c1218233047a09841338137027a050c0a4814f02ae15f42c2825505a207440e48587038208ec15e8279036605440d5815903460a040cd816b032605cc147829703120a840c88245033215c40d081bf03520aec0d845758002002c00480150006003c0038013000a004417682fd07fe1004231846107ce005c08f8121043a093c01d8209024a049c10383990ae607742ba82590af6061c0c78197033e069c0d782b9037a161412a82d103a207240e082bd036606ac0d1819b032615dc1238587047616041e583a7084a0f4c1e682330b060efc122829f032206640d081a903620aec0df81c70592073c12982cf0832076c16d81e705c6096c24785590186036406580d10a3e0f1c2a145838002002c00480150006003c0038013000a00441ad835d05fa10041a6846108be0dcc1d283e7002e047c0168031006e048411882350482093c104822b0246049418e83990ae615d412c822f0252097c1318269027204fc0a2827b02a6056c0b1816b02e60a3c2c18409082a15c412981bf05820b1c15d81cf03620b3c0d481db05aa068416d819903ce06440f6818903e2060c14b81f504060a441218175077205b40b2828302ba08f40aa83bd04fa051c137823705ee15fc07980fd01ba03842908541044a1104110825706b213ea2c0c0010016002400a8003001e001c009800500220d6c1ae82ed08020d34230845f06e60e941f380170042047c0188037024208c411a8241049e04ac104822b0246049418e83990ae615d412c8581046609841338137027a050c2bc83a9084e0dfc2c4822f0252097c1318269027204fc0a2827b02a6056c0b1816b02e60a3c2c184150ae2094c0df82c1058e0aec0e781b1059e06a40ed82d503420b6c0cc81e7032207b40c481f103060a5c0fa81f904060a44121817505120ee40b681650506057411e8155077a09f40a3826f046e0bdc2bf80f301fa037428e852104260e741128441047e095c1ac84ff09f60e5c17f84de8aff000417482eb003e15fc29e8211095e134418682508b07002c001800f000e004c008841706e6005c08f8121001a082409283990aea091428282a100fe043414b80b3023a090c050811b0772155c20c85208b1300040058009002a000c007800700260044200846308c20e941f38017023e048410e824f007608240928127040e0e642ba8259077e091414f8191033206840d481b1057606fc0e382c9039e094c1678419081e076c16d81e705c6096c24785590156030c05980d9010e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x4000000000000000000002009000040082000090000020050000410402000260 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000000000002009000040082000090000020050000410402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18371001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x914117829f02520a5412f812f04c6099c1198137079609b40a28275029605440ac8161050205a411e8171051a09041b2823909320e1c2848527013a02cc044457b8002002c0048015000e004c008835b05da105c25584a7002e047c090821d046204ac104812704f209ec0a8814502b209b40b08281026e05a411e826702e204bc130857b04be08cc09483cb070e08bc2848379077e02742ab80b3012915e600480150006003c003801307fe100425684ab094e1294251825504b200ec1038179051e0a54120818706d6116c0c7824f04b6065c171819f03ce069c16d81af03b60ae416781bd039e0b1a2bdc0010016002400a800f000e004c1ad84170956129c25284a30462144c04180eb016603f404e80e30af6097c094822f06f20efc2ab457b80120054001800f00220bb417e84a3002e047c090821d0412049c097826304ce08cc09b83cb0a1e09b41ea857b048e0d941528241030e0a541464573836e15cc0de45758002002c00480150006003c008835b05da12942518231025615d40d981ab0346066c0c9818b076e0e3c1c98243046608f414c82610af2054c0ad828302da05d40bd8291052e09040c4836b0322093c0cc82bb034206c40d445798002002c1ad835d046205340a3826f027215e411a826904ce098c09b825f04da04a40a2822f04f60de411d45798002002c1ad823106f60d7c11d822f04f604a40a2825f04da098c09b81328afb00040058009002a000c0078007002600441ad82ed0946047c090821d046204ac0938575036606ac0d1819b03261054209842f048a08ec15081830afa0d941b88241052205d40b68579076e0e3c1c98243046608f414b8261051e04c40b9813502d609ac140814302b2054413c45798002002c007801106b60bb417e8017023e048410e82310412048c0928127073215d40d981ab0346066c2bc836d072a0d7c117812904be04bc098813504d6050c13c815102b205840b48171051a15c4121857f052a05cc14f816b054e058c123815b081e10640a9827b028a09b409b813304c608cc1e583d50a1e031c07480d901fa030c06e855908a614822b8c0130022005c08f8121041204941cc83b90776160c06780f301b203f405d80dd0a66116429045798002002c0048015001e00441ad835d094a128c00b811f02420034118812b025a08240928399046a144c132808301d604d405980fd04d6028406d81430a0a09e40a8815902c205a40b8828d0af2099c09b826d028a09ec0a9815b02c60a0c0b5823d02e60e242bf851d0772090a2bec0010016002400a800300220d6c1ae82eb05da0bf425180170036007408f802302420874118812b025a08241078123024a049c18e83990aea15f40b9857102d60ca410a816302b6054c13d814504da04dc2b7812f04c2097c119812907960e3c117835f046a15e4132813504d6050c1398279047205441b781590a120584140809d01d203fc0b4823d016603f4085817109320e24042808901ba04140bb828d0a56147c2bb8241095210641218331065a1454123829307ba083414e84e3054a01040cc8055034201140d484cd056a0c84126457d8016003c0098011002e047c0908209024a0e640bc857f04860edc1dc83bb0afa16041b683950b06033c07980d901fa02ec06e853308b214822c1c0150a76131c29c45818002002c1ae82350af215ec133826d026d15f6000800b0006003c1ae8373046a15e42be826702b604dc0a9826d04f605122bfc009002a000c007800700260ffc20084ad0956129c25284a304aa096401d8207052a0a5c14f828f032209040cc836b08b60684127825b03520b8c0d881e705760b6c0df81db038e0b3c0e7457d8016004417e8017023e04840068209024a0e642ba81b30356068c0cd83b90aee029c07980b301fa01fc06e85050a3a14841c48419047a091c14182a702da0a7c0ba818102f515ee0048015001e004425284a3023e048409282390a2609d4041827d01660554053815d02ca05b40ba817b052e090c1db83b9077614ec26385388af300040058009002a003c008835b05da0bf425284a3002e047c090821d046204ac1048125024e0e642ba81b30356068c0cd812f04c2097c119812907960e3c11785790a26020c059809d0142143c28483d506fa091c28e82a707720a7c14a82428af3002c00882ed05fa005c08f8121043a08240928127073215d40d981ab0346066c1b7850901d203fc07e810b01ba0384082857704860a5414f82a7048e103c20c83d50a3e0f1c2a145778022047c090812507720eec24d85388aeb002400a800700260ffc20084ad0956129c252825504b200ec10381ef03d20b740ee82d103a207240e081b9057a06fc12781c708ba073c12d82cf05c6076c0f382da8ae7002400a800700260ffc20084ad0956129c252825504b200ec10381ef03d20b740ee82d103a20b1c16481cf037e0b3c15d81db049e0b6c22e81e705c6096a2b8c001001600441ad835d05da005c08f8121043a08c4095812d04120494093839902e605ac0b1815b02a609ec0a2826d026e15bc097826104be08cc09483cb071e08bc1af823504ca04d4135814304e609e411c815106de05642848161050203a40b4823d01fa0a1c1c480dd047e0e7c28e456f8002002c001800f06ba04c41338135046a09ac1b982730471) (ReplayFast.packedGroup 5 0x6f415c81af034e067c0cb818f030e0a7414a8245051a0efc0b8822f02d204a40b0825f02b204bc0a8826704f204dc0a1813c8ae700040058009002a000c0078007002600441ad82ed05fa0ffc20084ab094e12942518017023e048410e823104aa09640958209024a049c1cc857d046e0d8c1b38241049e15d40f382db03b60b3c0e781c7037e0aec0d881a9034206640c88415048a0a7c14e8295054a0a341238171083205a40b0827f02b208f40a88279028604f409b8267025e098412f823302520f2c1c383d5045e142c1c480e90a3e03f406e45778016002400a8003001e001c009801105fa0ffc20084ab094e12942518017023e0484006825504b2082409283990afa08dc1b183670482093c2ba81e705b6076c16781cf038e06fc15d81b1035206840cc83b90aee029c0798105016603f4085807f012a037407f85210a3a100c2b9841508320914282824707120a9411e829d04fe05fc0b4828d02e115ce000800b00120054001800f000e004c008835b05da0ffc20084170956129c25284a3002e047c090821d0462095412c8209024e15f411b836306ce0904127857503ce0b6c0ed82cf039e094c2ab82c7077e06f411782b9025206bc12f81a7025e067c1338197026e063c09e81870286060413c828f02a205cc0ac816b02c60a040ad823d02a609ec0a2813f027209a4131823307960e1c28445758002002400a800505d20bac256811f024200ec09182070afa08dc17b81ed05c607c412d81f5067213422bec0010016002400a8003001e001c009801106b60d741ff8401082e12b425584a7094a128c00b811f024208c412a8259007608240928207073207bc0f482dd03ba0b440e8857d04a60b240df85750ae606c40d481a1033206440c481830af2090c1dc83bb0b06029c0798105016603f40858083012a037407f851d080608ec2ab83bf078208bc11a85130252097c0978267026e09b40a2827b02a6056c2bd816d02ea05ec14881810482061c1b5845b031e093c12d819705c6067c0f381a705b606bc0ed82b9059e06f40e782c68af700441768017023e048410e8209024e0594141815d047a055413e814704de04e4134826304660f2c1c385088af300040058009002a000c007835b094608c414b857902e605ac0b1815b02a605340a3826f027215ec1bd83c106be08ec122822f04f60a7c0948145052a097c136812f026e04c42b7813506ca09ac1208143051a09e40b8815102d205840ac457b8002002c00480150006003c009801106b60d7417684a3002e047c090821d046204ac0968209024e08d41328269026a09ac0a1857b0476100c20283c306f2)) (q (ReplayFast.packedGroup 4 0xd741ff84010956129c25284a3002e047c090825504b2082409283990afa08dc1b183670482093c2ba81e705b6076c16781cf0ae208ec201841307860dec1298245046a0b1c13381bd026e0ae409e81af0286069c0a4819f029e065c0ab818f02be0a740b3816f05160a4c12183b90b06147407980fd01b915c6000800b00120054001800f06ba128c2be823706c20d8c120857303020a3c0b9816b02c6056c0a98579026a04ec0a0827b04ee053c0ab815f02ce05bc1458571046a15dc1338239026e09cc09e45718002002c00480150006003c0038013082e12ac25384a30afa08dc1b08363048215cc2bc813502760db41ca837306f60f0411c827104f205440ac816102d205c414682950486160c2b880a70aae02cc04a45798002002c1ad835d046204ac096813104ca04bc11a825f06be04a4117457380120054001800f000e004c1ff84010956129c252825504b215f411b8367049e15d40f382db03b60b3c0e781c7037e0aec0d881a9034206640c88187053e063c1228197082a067c12981a7058e06bc0de82b88b07004408f8121024a0ee41dd85828aef00040058009002a000c007800700260d6c1ff84010956129c25284a30462095412c857d046e0d8c1b38241049e15d40f382db03b60b3c0e7857704860a4c2b98253058e) (ReplayFast.packedGroup 3 0x40058009002a000c007801106b60d7417684a3046204ac2be823706c609042b98579026a04ec0a08575076e0e3c1c98243046608f414a8261051a05c40b4827f02ae053c0a48277028608ec09e837b026e099c11a45758002002c00480150006003c008835b06ba0bb425284a3002e047c090821d046204ac10481270afa08dc1b08363048215cc0c0828f02e605ac2bc8135027605042ba812f04c2097c1198129079608bc1af8379046a08ec13b814f02ae057c0b3816f051615dc11c851304e2020c13c80b302a202740ac850905020e0c11e45758002002c00480150006003c00380130022)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x8000000000000000000002011000040002000090000020050000410502000260 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000002011000040002000090000020050000410502000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa3c0b9816b02c6056c0a9827b0476100c1e1851f048a110414f82a7048d160e005801305fa005c08f8121043a0824093818905420a9c1228247080e102421e84410a851606008811f024204941dc83bb098614ea2b8c1c70ae206fc0c882bb033206c40d481a08ae706042b9828f02e605aa2bcc0010016002400a800f000e004c008835b05da0bf41ff84a7094a128c00b811f024208741188255025608240928127073204bc130825f046604a41e5822f06be144c04180b3013a0284284850f06fa10ec1ea851d0af6091c1dc82cf054e090c0e78571052915fe000800b06b60d74118812b025a15fc097825f025208bc1af8379046a08ec1328279026a050c135457f826215fc09a814304d515ce000800b0012005400784a50946047c090812502c20a040b4823d02e20a3414a8243077212742b980a70166020c289836d072a0dec1e085788aff0004005835d029609e40a2823b04da0dec09b8267046915f6000800b00120054003801300220d6c17683ff094e08c412a812b076e0e3c21c8393048608cc11e8261026204d413581430292053c0ab827f02d205c414682950af60b3c0e781c70ae206fc0c882bb033206c40d481a08af7002400a800700260bd41808401095a12ac08f80370242096401d822b0246081c0f781e905ba076c16a82db04ae079c19281ed05c607c412d820306820d5427c456f8002002c00480150006001c009800506b60d7417683ff080212b425584a7023e048412a82590076048c103856f039e0b3c0ed82db03ce07b417181f104b6081422e845b067e0cdc1a084cf007e015402484d3067a0d4c280456f8002002c008835b06ba0bb4118812b038e06fc0dc81b30356068c0cd81930ade05d40b6816502ba05542bd857d071e0e4c119823d04c20a0c0ad8153029a051c13781390afe09ec11d837906f608bc11a812904d2098c12f457f828a15fc13681368afb00040058009002a000c0078007002600441ad835d05da0bf420b84ab094e12942518017023e048410e8231025604b41048125024e0e642be82450b0208f42c1823b04fa15dc097826104be08cc09483cb045e0d7c1c48383046a1424132809d01d204d405980fd04d6025406e81430aae147428f8279077210640a88243048e05641538161053e05a414a8171051a05dc120829306d60a7412782a5057606640d881a9034115de000800b00220d7400b811f024208240928399026204d4135857706be0e2411a8267026e09b40a2827504f608e40a9849902b6058c0b5817302f215d412183b90a3a15cc06e80fd01e515de000800b06b608c4117857704be04a22c1c0010016001c009801106b60d7400b811f024208c410481250732100c209837906f6094c1178235058e04a40de825f036e04bc0d88267035204dc0d0826d033205140c8814b053e05440ac816102d205c40bb858304860ee41dd849d0a3a14e406e80fd01e5160e00480150006003c25284a305260a5414e828d031e09040cb836b033e093c0d382b9035d1606000800b002600441ad835d002e047c0908231041204941cc828302b6054c0a685810476100c1bc837b045e08d4094825f025e099c09b826d028a09d40a5823902a20564140816b02e605e42ba82430772126c28e857301ba03f407945818002002c008835b06ba0bb400b811f02420874118812b025a0824092812704f6051413681370afe04bc130825f046604a41e5822f06be08d4132813504d6050c1398279047205441b781590a120a0407f816b021605cc08281790aea090c1dc849b0ae515fe000800b0006003c1ae813104ce04d411a826b06e609cc11c457d8002002c1ad835d046204ac09683bf07820f0c1178235047604a4132825f026a04bc13582670aee04dc11e826d050605140ad815304f515ee003801303120a840c88245033210540d0825303520b1c0d881bd036d15be00480150006003c0038013094a128c0bd8181030e063c0cb819f034e06bc2b78245082a094c16381bd036e0ae40d8824f03520dac0d0824103320a440c88189030515be00480150006003c25284a305420a7c0c181910522066412081a106d606a412782bb036115de0058003001e047c090812502ca05740aa827d028e09bc09c8577048a15bc150836d072a0dcc11c827304f6054c0ad816302d605cc0bc857504860ee42bc457580120054001800f094a128c14b8575051e0644120819906d6068412781a9057606c22bcc009002a001c0098011082e12ac2538017023e0484104812507320eec24e8573014e033c07980b301b203f404a80bb01ba155c29984590a4115de000800b000e004c008835d05da005c08f8121043a08240928127082a0f041298235058e099c13481bd026e098c0db826d046606c40a28275079606a413d82390342054c24c83870332056c284819102c603fc0c4816b021605cc08281790aea090c1dc83bb0a7115d600480150006003c25284a3052a0a5c2b8828f049e0dac12045738022047c0908125077614e22b8c0070026061c14f818f048a065c20a819f04a6069c16381af037a0ae22b7c0010016002400a800f00220d7417684a50946005c08f8121043a00341048127046a1414134826700fe036c1318137016603f4119826d013a03ac1e5838f028a144c284827b070e054c11e828302b5) (ReplayFast.packedGroup 5 0x8240928127073215bc1b0823504ce04dc09e85830a3a100c11d827b04f205141398151027e08e40ac813909360a041348539047a04141c4810b045e03fc094825f04c608cc1e583870a11160e0048015001e129425180a101ba02cc07e808301e6144c24d85388af300040058009002a000c007801300220d6c1ae82ed0946005c08f8121043a08c410481270ade0d841b18241052a0a340b8816902c205640a8814b028a04fc09c8579026204d409d8581029209e40a7823b02ae100c202837906f609fc1178235047a04a4133826904be04dc131813d046609cc1e5823909320e1c2848527013a02cc04445818002002c001800f06ba15bc1b0814304e204f411c813706e6099c11a45798002002c00480150006003c003801300220d6c1ae82ed05fa0ffc20b84ab094e12942518017023e048410e823104aa04ac0968209024a049c1cc856f06c20d8c1b38241049e04bc130825f046604a41e5822f06be0de41df8235047609141328279026a04ec0a0827104ee08e40a7836f02ae14240af827f013a03a40b3823d016603f40b784990712022404a80dd0516147c29585570526127c20c829d0af6091c16782a5039e06640e381a1037e06a415d81b08aff00040058009002a000c0078007002600441ff84010956129c25284a3023e048410e825504b200ec0928127040e07bc0f482dd03ba0b440e8856f06c60d9c1838241049e061c14f818f048a065c20a83c3033e094c11d81a7059209ec0d781530572056c1608163050609440b5823d087e05cc24f828f0ac20a5c081824302160ee41dd81050a7515f600480150006003c003801300220bf41ff84010956129c2528017023e048410e825504b200ec1048123024a049c103839903de07a416e81dd05a207440e481c10ade0d9c12782bd036606ac0d1819b03220a9c0cc8247034210f422081a90abe06c406a80f50576036407e81bf01860374164852104a6114c20785588adf00040058009002a000c00780070026004417e83ff080212ac25384a50946005c08f80350242087412a8259007608240918125024e081c1cc81ef03d20b740ee82d103a207240e082370ade0d941b483710612090412782bd036606ac0d1819b032615f42bf815102b205840b48171051a15e42b98571039e0b3c2bd8229088a16041e08245053e06441538199048e068421e8441035206c415d81bf05860b241288253098a103c2af80d501ea036407e80c301ba156422985208b0300040058009002a003c009801106ba0bf425284a3002e047c0908209024a0e6411a851304ce020c09b80b304da028405380a9028a16041218583052e)) (q (ReplayFast.packedGroup 4 0x441ad82ed07fe129c25284a304620954095856f06c60d9c120824f0af20edc1c784390726090c119857b047a09841678131039e04d42b8813b052a1604146814902e2053c0b4827f02ad15e6000800b00120054001800f000e004c002801106b60d7417682fd07fe100425684ab094e12942518017023e00d401c8121043a08c412a8259007608240918127040e07bc0f482dd03ba0b440e8856f06c60d9c181830705ee09041278579030e15c40c781cf032e0b3c0cf81db0af6069c16d8229088a06bc0f382b903da0b8c0f8825b040a0cfc1a08501045a15f40c4829f030609141488407081210541df83c102ea094c117823502da0b24094857f037e0b0412f81450576094409f81b1087e04e40d482690342098c0cc8233054a0f2c287824701d2110407e80e10a8515e6000800b00120054001800f00220d6c17684a50946005c08f8121043a08c40958209024a049c1cc856f06c609040c0828f02e605ac0b1815b02a615e412183b9077615dc097826104be08cc09483cb045e0d7c2c1851d06fa142404e80ff0166042c04181050a26126c29c45778002002c00480150006003c251856f06c609040988135027616042bb837306f615cc11d815902a209e22bbc0010016000c007801300220d6c1ae82ed002e047c090821d0462) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x8000000000000000000002011000040002000090000020050000410602000260 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000002011000040002000090000020050000410602000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6bc2c082408aeb06dc2ba81bc8b03002400a8003001e001c00983ff080212b425584a7094a095412c803b040e0dac22d824f04b60ae417181bd03ce0b1c16d81cf03b60b3a2bdc0010016002400a8003001e001c009801106b60bb417e83ff080212b425584a7094a128c08f8121043a08c412a8259025600ec09382070aee06cc0d581a30336064c15081830af609041b5845b06c6093c12d823705c609ac0f3814305b6076c16781cf038e06fc15d81b1035206840cc8191053e06040bd817502da05940ae81550b02097c094822f06f20efc11d827902a205640b0816902e205dc2c18243052a0a4c0bc829d02e60a940b5824702c60a040ad823d02a60e4c13d814504da04dc133826104660f2c2bf45838002002c00a801106b60bb400b811f024208c40958209024a0e641db83b907760ed4119826104ce04dc136814504f6054c0ad8283047a0e2428e80a101ba02cc07e808901e614ac264853c8b03002c00380130022005c08f8121041204941cc812f04ce04dc1368145029605440ac816102d205c40bb85790476100c202841304a60b1c0de82b9035e069c0cf8197031e0a740bf829302f2090c0b983b7077205ac28e8281014208f405980890a4d15e6176827d04f6051c0a9826f02b604e40b1826902d6098c0b9823302f20ed414a82428af700040058007002600441ad82ed05fa047c090821d0462049c2bb81b30356068c0cd829102ea05b40b2815d02aa15ec11983cb071e0ed41f882430af208bc094825f025e099c09b813d028605240a7815702be059c0b7828b05260a740c78197033e069c0d7858102a205640b0816902e20a3414a829f03220a9c0cc8247034206a40d881b7037a15d41298415082615fa2c0c0070026052c13c8145047609b420982370afa094a2bcc0010016002400a8003001e001c009800505d20bac17e83ff080212ac25384a5023e048412a82590076048c10381ef03d20b740ee82d103a207242bb81b30356068c0cd8379077e08ec13b814f02ae057c0b3816f05160a4c14e857f048e0a941538199053e06842b981a9046e06c41b382f7049e0aec0df82c3038e09440e7830d059e13440ed81f505b607c40f681e68aff002400a80070026004417684170956129c00b811f024208741048123024a049c1cc83d50a1a027406380e90166036407e8095018603742ab842f081e10642ac84530a4115ee000800b06b608c4095826104ce04dc09e81430af605440ac816102d205c4146817f053a063c0cb819f034e06bc2bf8379047615e414f81910b02066412981a1035206c40db8575037915e600a8011002e047c0908209024a0e640c08295051e090c0b983b707720eec0b58281047a0e2428e80a101ba02cc07e808901e614ac264853c8b03000400480150006003c0038013000a0ba417582fd07fe100425584a7094a047c090825504b200ec091820703de07a416e81dd05a207440e48577036606ac0d1819b03220a9c0cc8247034210640d481b10b02056c0a9827b0af205140b5826d02e608dc147836705ee0a5c127824305760fd40df82c304a2071c18681cf09a20b3c0fa81db03e20b6c0f681e68b0300540088017023e048410481250732058c141816b047a05cc1c98389051e147c14b80a101ba090c05980fd07720eec04480f30a7a1324295457f8002002c003801300220d6c17e8017023e04840068231041204941cc8577036606ac0d1819b045e04a412f826304d204e409f81450afe094c20a84130476141413d807f02a602cc0ad80a102c60a0c0b5823d02e60e4c1478181052e0a7c12182a70772091c20c85208aff15f411b826f028e15bc0c88199034206a40d881b70aea06f22bec00100120054001800f000e004c00282e905d60ffc20084ad0956129c252811f0242095412c803b0246081c1b382f7049e0ae40de82c7039e0b3c0ed82db03ce07b417181f104b607d419c84d08af70004005835b0462052c13c8145047604fc1bc8139045e09a4094826304bd15e6000800b00120054001800f000e004c008835b05d60bec17e83ff080212b425584a7094a005c08f8121043a08c412a8259007608240918125024e081c1cc8577036606ac0d1819b03220a9c0cc8247034206a415981b1056a06dc0de857504a6104c217840f083208ec13c827b02a205140ac813f04da0a0409c8237047a09a41b3839304c6093c12f82bb025206fc11781c70712073c28f82cf0142032c0ed80b301b20b6c04080c303ce141c2ac81ed05c60f7c228845703e2096c126824b03fa0ce419084ea8aef002400a800700260ffc20084ad0956129c252825504b200ec10381ef03d20b740ee82d103a207240e081b9057a06fc12781c708ba073c12d82cf05c6076c0f382da8aeb002400a800700260ffc20084ad0956129c252825504b200ec10381ef03d20b740ee82d103a20b1c16481cf037e0b3c15d81db049e0b6c22e81e705c6096a2b9c00100160d6c1ae82ed046204ac0968181051e05cc0b5816302b6054c13d814504da04dc2b8812f04c2097c1198129045e0d7c11a8265026a09ac0a1827304f208e40a883b502b2090c0b0829502d20a340b845718002002c001800f06ba04c41338135046a09ac1b98273047115be000800b029a09f40a9823b02b60f0c0b1824502d60a7c0b98181051d) (ReplayFast.packedGroup 6 0x56c11e8153072609ec0a2826d026e04cc131823307960f542bf83cf0b0a147c290838b0756114c292855901e203f40724585800e004c17e8417002e00740138209041e15ec2ba8253082a028406e8115016603f408e808f01da043c28d85430a8e0ff410c853e8afb002400a80070026001400882ed094e128c00b811f024208741048125024e0e642ba8253082610bc11d83b707720eec29080a10196037408a80b301b203f408e8087011e02e407680f3021e160c11e828302b6054c13d814504da04dc099826304660f2c292837f0a45160e003801300220bf420b8017003a047c0138121043a082410781270af615d412984150826127429e84af0a320f2c1ea857f0a86151c1e7821907c614fa2bcc0010016002400a800f000e004c00882fd094a128c00b801d023e048410e8209041e048c0928127073215dc0d981ab0346066c2bd857504a61054217824506be144c04180b3013e02840558579053e0a9c123840f083215642298521076e0e3c28b45798022005c08f8121041204941cc856f03020a54147824302e60edc1dc816b0a3a0a041c4823c8adf002400a8003001e001c00984a30af615d412984130476160409a817902e605ac0b1815b02a609ec2b7823704d6050c1398279047205441b2815904820584146817102d115be00480150006003c0038013094615ec2ba8253082608ec2c0813502760d841b18239048209c4146827902e205440b4816102b11606000800b06b60d74118812b025a04c4132812f046a097c1af8129045d15d6000800b00120054001800f000e004c1ad835d07fe100425584a7094608c412a82590076081c0f781e905ba077416881d10af60b242ba81b1035206840cc81910312060c2c08241052205d40b6816502ba05542b781470af208ec2c1823507820d7c122822f053e04a40c0825f051e04bc0b9813102d604d40b1813b02b6054c13d81450afa0a740bf828d02e205a40b0815902a209e40a1827104d608e41b082368afb002400a8003001e001c009801105da0bf41ff8401095a12ac25384a5023e048410e825504b200ec0938207031e0a940cb8247033e0aac0d381af0afa08dc135857304da050c1b4813704f2093c09981510572098c0ac81bd058208cc0b08281058e0f2c1c7857f02d208f40e783cf02e20b3c124828d03b60a5416d824303ce0fcc0f682e304a207c412d832306220c2c0ff835309dd160e000800b00120054001800f002600441ad82ed05fa12942518017023e00b401880370072048410e8231025604b4104822b02460494093831d073215ec13281350276160c11b826f04d604e40a1826904f205440ac816102d205c4146817f0ae208bc094825f025e098c1338233026e0f2c1c7826d028a09d413d823902a60da40ad824f02c60a0c0b5823d02e60a241478181052e061c14f8243031e0a9412283b907760fcc24e8197048e101c20483c1033e0aac1ea8513034e020c0d780b30572027405080a701520b04286851d0a4214f42a08251079e0e74112822d0442092411f831106160ca427784fb00ea01dc03745718002002c0048015001e001c009801105fa105c25584a7094a128c00b811f0242082409283990af60d7c1df8513048a020c075829f053a02cc07e8295054a02840718243048e155c1db83b9083214822c1c0010016000c007835b046215ec1b0857d0b0608e40d7817304e2069c0b58279033e058c0a8819702b605640c7815302c209ec0b4827302e204f4146813702fe099c14e812f048a097c1df8129045d15e6000800b00120054001800f00260d6c1ae84a5094608c42bd840307860de41bd8245045e08d4289829f0252020c12f80b3025e02841338137027a15e411b83610afa08e40d78273034e052c0cf8151032e05640c78161053a05a40bf828d02e115e600882ed002e047c0908209024a0e64137826d02720514134814b04c605441198159071e058428e8169077205c4121829505191606000800b0006003c1ad835d046215ec1b183650b0208dc11c81af034e067c0cb818f030e06040bd817502da05940ae81550af208ec1e1837906f609141178235053a04a40bf825f02f204bc0b9826702d604dc0b1826d02b609d40a9814c8af30004005835b06ba08c413e827504da04dc2bc823507820d7c122822f053a04a40bf825f02f204bc0b9857102d609ec0b1815b02a515e6000800b06b608c4095812d04ca099c09a812f04d6097c139812904f608bc0a983bf02b609140b1829d02d605fc0bc81728af700040058009002a000c007800700260d6c1ae82ed094608c4095812d075e0dc41b9837706ea08d41328135027605042bd8245082a0efc1e18253045e08ec094825f025e099c09b813d028609e40a8815902c205a40b88575036206a40d08199032206240c1857904860ed4119826304d204e409f814504f6054c0ad816302d605cc2c1823704de051c13e815502ba05940b6817502f60a440c08241030e16040c781af032e069c0cf458380120054001800f09460d8c2be8241035e0a3c0d38181033e061c0cb818e8af3002400a8003001e128c14b817b02ea05b40b2815d02aa15e411b83630afa09040d7828d034e0a540cf8187032e063a2bcc009002a128c136814504f615e40a9818702b6063c0b1819702d6067c0b981a7051e)) (q (ReplayFast.packedGroup 4 0x15ec2ba8253082a104c122823b0542060c2c08135027615bc148817502da15fc11b836106ce0bdc11c824f04e209e40a881590af215cc0f382db03b60b3c0e781c7037e0aec0d881a9034206640c8829f052a090c1db83b90776160a2b9c0010012005417482eb095a00ec10381ed05c607c412d81f5067213422c1c0070026004417e8017023e048410e8209024a049c1cc857504a61054122856f02fe0a740c882a5053e091c0c0840f08320a3c29081730142037408a816b016603f408e8281011e03b4079810f0b0608f22bfc0010016002400a8003001e001c009800506b60bb417e83ff080212b425584a7094a047c090823104aa096401d8123040e07bc0f482dd03ba0b440e881c90aee06cc0d581a3033615d412984150826091411d8581026a15bc0bf829d04d6050c13c815102b215e4117812904be15fc12382a5054e066414f81a103020a542b981a9051e090c1b481b102e6093c0b582bb02c606fc161815b038e054c0e7827b059e05140ed826d05b604dc0f3813303da0b8c13181f104b608cc102833f066e0d041f9825106a60cf4280457f800e004c00882ed002e047c090821d0412048c0928127073215dc0d981ab0346066c0c9857504a61054209842f048a08ec150840f083215f41218297051e05cc0b581630502) (ReplayFast.packedGroup 3 0x2002c00480150006003c0038013000a0d6c17582fd07fe100425684ab094e1294251811f02420874118825504b200ec0918127040e0c74178857504a6105420982450ade05fc14e818f032e067c0d381af0aee09041b5832f08b60d8c196824f04b608dc15c82e3037a079c0e282db039a076c16682cf03b2073c16c81c703ca06fc17082bb03e206c40fb81a9056213740d083270332092c0c882a508220a7c2b8824703020a54117841902f6090c094817504be05b42be457780120054001800f000e004c002801107fe100425584a7094a047c090825504b2048c0928577036606ac0d1819b0326)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x8000000000000000000002021000040002000090000020050000410502000260 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000002021000040002000090000020050000410502000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1f0421)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x20000000000000000000000000000000200000000 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484a10029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x8000000000000000000000000000000080000000000000000000000000000000 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  by_cases h_127 : (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1)
  ·
    have b127 : plus l z d 127 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 62 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_127)
    by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
    ·
      have b63 : plus l z d 63 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_63)
      exact peel_all [127,255] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b63,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_80 : (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1)
      ·
        have b80 : plus l z d 80 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 15 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_80)
        by_cases h_16 : (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1)
        ·
          have b16 : plus l z d 16 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_16)
          exact peel_all [33,161] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b16,b80]) rfl
        ·
          have b16 : plus l z d 16 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
          exact peel_all [5,6,9,25,32,34,40,46,64,66,77,100,103,121,138,156,161,169,255] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b17,b20,b23,b32,b33,b38,b50,b51,b60,b69,b78,b80,b84,b127]) rfl
      ·
        have b80 : plus l z d 80 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 15 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_80) (eq.mp a))
        by_cases h_16 : (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1)
        ·
          have b16 : plus l z d 16 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_16)
          exact peel_all [5,6,9,25,33,34,40,46,64,66,77,100,103,121,138,156,160,169,255] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b17,b20,b23,b32,b33,b38,b50,b51,b60,b69,b78,b80,b84,b127]) rfl
        ·
          have b16 : plus l z d 16 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
          exact peel_all [5,6,9,25,32,34,40,46,64,66,77,100,103,121,138,156,160,169,255] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b17,b20,b23,b32,b33,b38,b50,b51,b60,b69,b78,b80,b84,b127]) rfl
  ·
    have b127 : plus l z d 127 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 62 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_127) (eq.mp a))
    by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
    ·
      have b63 : plus l z d 63 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_63)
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
          exact peel_all [31,159] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b15,b79]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
          exact peel_all [5,6,9,25,34,40,46,64,66,77,100,103,121,127,138,156,159,169,254] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b32,b33,b38,b50,b51,b60,b63,b69,b78,b79,b84,b127]) rfl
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
          exact peel_all [5,6,9,25,31,34,40,46,64,66,77,100,103,121,127,138,156,158,169,254] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b17,b20,b23,b32,b33,b38,b50,b51,b60,b63,b69,b78,b79,b84,b127]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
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
              exact peel_all [15,143] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b7,b71]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,25,30,34,40,46,64,66,77,100,103,121,127,138,143,156,158,169,254] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b17,b20,b23,b32,b33,b38,b50,b51,b60,b63,b69,b71,b78,b79,b84,b127]) rfl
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
              exact peel_all [5,6,9,15,25,30,34,40,46,64,66,77,100,103,121,127,138,142,156,158,169,254] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b7,b12,b15,b17,b20,b23,b32,b33,b38,b50,b51,b60,b63,b69,b71,b78,b79,b84,b127]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [5,6,9,25,30,34,40,46,64,66,77,100,103,121,127,138,142,156,158,169,254] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b17,b20,b23,b32,b33,b38,b50,b51,b60,b63,b69,b71,b78,b79,b84,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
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
          exact peel_all [59,187] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b29,b93]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          exact peel_all [5,6,9,25,34,40,46,58,64,66,77,100,103,121,126,138,156,169,187,254] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b29,b32,b33,b38,b50,b51,b60,b63,b69,b78,b84,b93,b127]) rfl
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
          exact peel_all [5,6,9,25,34,40,46,59,64,66,77,100,103,121,126,138,156,169,186,254] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b29,b32,b33,b38,b50,b51,b60,b63,b69,b78,b84,b93,b127]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          by_cases h_72 : (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1)
          ·
            have b72 : plus l z d 72 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 7 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_72)
            by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
            ·
              have b8 : plus l z d 8 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_8)
              exact peel_all [5,9,17,25] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,25,34,40,46,58,64,66,77,100,103,121,126,138,145,156,169,186,254] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b17,b20,b23,b29,b32,b33,b38,b50,b51,b60,b63,b69,b72,b78,b84,b93,b127]) rfl
          ·
            have b72 : plus l z d 72 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 7 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_72) (eq.mp a))
            by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
            ·
              have b8 : plus l z d 8 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_8)
              exact peel_all [5,9,17,25] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,25,34,40,46,58,64,66,77,100,103,121,126,138,144,156,169,186,254] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b17,b20,b23,b29,b32,b33,b38,b50,b51,b60,b63,b69,b72,b78,b84,b93,b127]) rfl
