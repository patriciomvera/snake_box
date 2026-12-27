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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 132507057823917)) (leaf 45636067449)) (.fork (leaf 53942691) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4440461) (leaf 693292364427837485998026178580)) (leaf 458677773053)) (.fork (leaf 56367819) (leaf 105015105904687)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138005152948451)) (leaf 440421933773)) (.fork (leaf 55204413) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4522421) (leaf 1064700371882249584611865968782)) (leaf 478275953455)) (.fork (leaf 58006419) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 137997233119323)) (leaf 51809779796)) (.fork (leaf 54548973) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4473219) (leaf 945862961526514563876414799934)) (leaf 467671458581)) (.fork (leaf 57105189) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 140204713140347)) (leaf 452503003883)) (.fork (leaf 55810695) (leaf 96218744217647))) (.fork (.fork (.fork (leaf 5021748) (leaf 1163737994057491022557568221270)) (leaf 57731273482279)) (.fork (leaf 58399683) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 134702859460661)) (leaf 48453926946)) (.fork (leaf 54319569) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456849) (leaf 841863304062557166928214392852)) (leaf 464584073995)) (.fork (leaf 56728311) (leaf 107212249784323)))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 139105067163771)) (leaf 443509318355)) (.fork (leaf 55433817) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 4555177) (leaf 1129071441495703231432567619656)) (leaf 34638307647519)) (.fork (leaf 58384669) (leaf 125908377215173))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 138004481400955)) (leaf 54494462076)) (.fork (leaf 54876693) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4489645) (leaf 1000319630567095617528907464724)) (leaf 472369652513)) (.fork (leaf 57613155) (leaf 121510599237781)))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 141304224768237)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 100617059377319))) (.fork (.fork (.fork (leaf 53401953) (leaf 1228113899115955198964373258352)) (leaf 66526426882073)) (.fork (leaf 42686259806) (leaf 131404458745903))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 133606032564323)) (leaf 47245819920)) (.fork (leaf 54139323) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4440525) (leaf 762606125262424593148619816980)) (leaf 461765157637)) (.fork (leaf 56531679) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 139104664461493)) (leaf 442032743119)) (.fork (leaf 55269957) (leaf 88521357615247))) (.fork (.fork (.fork (leaf 4538755) (leaf 1109271653573446052925511303232)) (leaf 13745036271621)) (.fork (leaf 58203051) (leaf 124807791796355))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 138001394393243)) (leaf 52883652708)) (.fork (leaf 54712833) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4473317) (leaf 990405230067978467210733617168)) (leaf 470758843163)) (.fork (leaf 57285435) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 141303419363537)) (leaf 454113813233)) (.fork (leaf 55974555) (leaf 98416693764227))) (.fork (.fork (.fork (leaf 53002939) (leaf 1208304440598833875863278780520)) (leaf 65427854876711)) (.fork (leaf 39729766433) (leaf 130304812884013))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 134706081079523)) (leaf 50601672770)) (.fork (leaf 54483429) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4456897) (leaf 931005867666333555936184696888)) (leaf 466194883345)) (.fork (leaf 56908557) (leaf 114909770817677)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 140204578398331)) (leaf 450892194535)) (.fork (leaf 55630449) (leaf 96217938911367))) (.fork (.fork (.fork (leaf 4563499) (leaf 1138976170440675999679115264076)) (leaf 53328528777241)) (.fork (leaf 58384737) (leaf 128108474212521))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 138004750229731)) (leaf 435992208065)) (.fork (leaf 55040553) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4497955) (leaf 1049828770395719859609753681960)) (leaf 473980461859)) (.fork (leaf 57809787) (leaf 123709085196433)))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 141304358904033)) (leaf 457066963705)) (.fork (leaf 56302275) (leaf 103915459813421))) (.fork (.fork (leaf 53746059) (leaf 66528305913909)) (.fork (leaf 44025258081) (leaf 132506252353681))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 133605897822307)) (leaf 46574649350)) (.fork (leaf 53975463) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440493) (leaf 742796666782183246296282071052)) (leaf 460154348287)) (.fork (leaf 56498907) (leaf 106113677910161)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 139104127393965)) (leaf 440690401997)) (.fork (leaf 55237185) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4522457) (leaf 1084492905179650891422031331382)) (leaf 7147429601283)) (.fork (leaf 58039191) (leaf 124805778268291))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 138001260044443)) (leaf 52212482138)) (.fork (leaf 54680061) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4473269) (leaf 965653078595662189055595044870)) (leaf 470490374939)) (.fork (leaf 57252663) (leaf 117111747322053)))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 141303419248833)) (leaf 452771472107)) (.fork (leaf 55941783) (leaf 97318390276241))) (.fork (.fork (.fork (leaf 5218380) (leaf 1193447346517305449837751713954)) (leaf 62125695688749)) (.fork (leaf 39058595863) (leaf 130303738880045))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 134705544192197)) (leaf 50064736314)) (.fork (leaf 54352341) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4456873) (leaf 911196409186092210183895384112)) (leaf 464852542219)) (.fork (leaf 56875785) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 140200686117039)) (leaf 443777786579)) (.fork (leaf 55597677) (leaf 96210556149799))) (.fork (.fork (.fork (leaf 4555235) (leaf 1134023806189564056888371396682)) (leaf 40133852209157)) (.fork (leaf 58384695) (leaf 125909316690019))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 138004481728683)) (leaf 434381398715)) (.fork (leaf 54909465) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4489713) (leaf 1030033818471898054197563752480)) (leaf 473711993635)) (.fork (leaf 57645927) (leaf 123708011454609)))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 141304358772929)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 102814740275227))) (.fork (.fork (.fork (leaf 53582199) (leaf 1257824460501553204927940493436)) (leaf 66526963769429)) (.fork (leaf 43488321625) (leaf 132505178579089))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 134702322065461)) (leaf 48051224604)) (.fork (leaf 54172095) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4440549) (leaf 767577834835439091427274276902)) (leaf 464315605771)) (.fork (leaf 56695539) (leaf 106115691372719)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 139105066770555)) (leaf 442301211343)) (.fork (leaf 55401045) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4538825) (leaf 1129066605497276867736515969096)) (leaf 30238650343447)) (.fork (leaf 58383297) (leaf 124808194449539))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138003407790235)) (leaf 53689057392)) (.fork (leaf 54843921) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4489627) (leaf 990414902064898750246514917392)) (leaf 472101184289)) (.fork (leaf 57449295) (leaf 120407194820635)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 141304224686273)) (leaf 455321920243)) (.fork (leaf 56007327) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 53205321) (leaf 1228109365533442170262822191216)) (leaf 66524279119897)) (.fork (leaf 41743278143) (leaf 130307497500845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 137997098901595)) (leaf 51272843340)) (.fork (leaf 54516201) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456943) (leaf 931005867666333557036501631032)) (leaf 467402990357)) (.fork (leaf 57072417) (leaf 114912724066501)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 140204578791547)) (leaf 451160662759)) (.fork (leaf 55777923) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 5014110) (leaf 1138976170883411369896696709196)) (leaf 53332555767837)) (.fork (leaf 58384761) (leaf 129207851311203))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138005018534011)) (leaf 437468783299)) (.fork (leaf 55073325) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4506025) (leaf 1049843277800734667185862017064)) (leaf 476799378221)) (.fork (leaf 57842559) (leaf 123709085556881)))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304358985967)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 105014166282395))) (.fork (.fork (leaf 53778831) (leaf 66528440279127)) (.fork (leaf 44964896879) (leaf 132506789388457))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 132507191861423)) (leaf 46173003905)) (.fork (leaf 53959077) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4440469) (leaf 703197093815532109814848192524)) (leaf 458812007165)) (.fork (leaf 56482521) (leaf 105015642808479)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 139100905971885)) (leaf 440556167885)) (.fork (leaf 55220799) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4522433) (leaf 1079557465668652625655670014100)) (leaf 478410187567)) (.fork (leaf 58022805) (leaf 124802288115811))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 137997233135739)) (leaf 51944013910)) (.fork (leaf 54663675) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4473257) (leaf 955748349207967563039883952259)) (leaf 467805692693)) (.fork (leaf 57236277) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 141302345244833)) (leaf 452637237995)) (.fork (leaf 55827081) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 5021876) (leaf 1168690358751333830316596068440)) (leaf 61029808201775)) (.fork (leaf 38118957065) (leaf 130303738617901))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 134705544077493)) (leaf 49796268086)) (.fork (leaf 54335955) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456865) (leaf 871577492225609516479488393248)) (leaf 464718308107)) (.fork (leaf 56859399) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 139105067229307)) (leaf 443643552467)) (.fork (leaf 55450203) (leaf 96210421899303))) (.fork (.fork (.fork (leaf 4555181) (leaf 1129071441495734758279226654792)) (leaf 37933755179011)) (.fork (leaf 58384693) (leaf 125909316427875))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 138004481663099)) (leaf 54628696190)) (.fork (leaf 54893079) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4489665) (leaf 1015176725534081272640691126410)) (leaf 473577759523)) (.fork (leaf 57629541) (leaf 123705863954577)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 141304224768245)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 53565813) (leaf 1252872095844639916863203786938)) (leaf 66526963769369)) (.fork (leaf 42951385169) (leaf 132505178546321))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 133606435217507)) (leaf 47380054034)) (.fork (leaf 54155709) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440547) (leaf 767577834835439091427274178582)) (leaf 463107498759)) (.fork (leaf 56548065) (leaf 106115691307167)))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 139105066262651)) (leaf 442166977231)) (.fork (leaf 55384659) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326301760)) (leaf 29140078338053)) (.fork (leaf 58219437) (leaf 124807926014083))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 138001528610971)) (leaf 53286355050)) (.fork (leaf 54729219) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4489617) (leaf 990414902064831194602836918288)) (leaf 470893077275)) (.fork (leaf 57432909) (leaf 120406926319643)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 141304224555201)) (leaf 454248047345)) (.fork (leaf 55990941) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 53188935) (leaf 1223161534459014884902752075886)) (leaf 65427989127267)) (.fork (leaf 40132468775) (leaf 130306155323589))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 137997098901563)) (leaf 51004375112)) (.fork (leaf 54499815) (leaf 69825498701903))) (.fork (.fork (.fork (leaf 4456937) (leaf 931005867666333557035696324664)) (leaf 466329117457)) (.fork (leaf 56924943) (leaf 114912724066449)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 140204578660475)) (leaf 451026428647)) (.fork (leaf 55761537) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4972718) (leaf 1138976170883397857448144502860)) (leaf 53328528793625)) (.fork (leaf 58384753) (leaf 128108474425541))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 138005018271867)) (leaf 437334549187)) (.fork (leaf 55056939) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4506001) (leaf 1049843277505555235159850156072)) (leaf 476665144109)) (.fork (leaf 57826173) (leaf 123709085524113)))) (.fork (.fork (.fork (.fork (leaf 4424193) (leaf 141304358985951)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 103916265447477))) (.fork (.fork (leaf 53762445) (leaf 66528440279095)) (.fork (leaf 44562194537) (leaf 132506789159081))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 133605898084451)) (leaf 46843117578)) (.fork (leaf 54122937) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440501) (leaf 757673105447744466510940487698)) (leaf 461630923525)) (.fork (leaf 56515293) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 139104127590573)) (leaf 441898509007)) (.fork (leaf 55253571) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4530727) (leaf 1109252612881106658073752371264)) (leaf 11545476112387)) (.fork (leaf 58186665) (leaf 124806046703747))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 138001260109979)) (leaf 52615184480)) (.fork (leaf 54696447) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4473315) (leaf 980510172086854270676569718796)) (leaf 470624609051)) (.fork (leaf 57269049) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 141303419314385)) (leaf 453979579121)) (.fork (leaf 55958169) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 52822711) (leaf 1198399711211152762293703704676)) (leaf 62129856897071)) (.fork (leaf 39192829977) (leaf 130303739125805))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 134705812644067)) (leaf 50467438656)) (.fork (leaf 54368727) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4456879) (leaf 911196409186092210184164016176)) (leaf 466060649233)) (.fork (leaf 56892171) (leaf 113812943986823)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 140203907735727)) (leaf 443912020691)) (.fork (leaf 55614063) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4555259) (leaf 1138971334737397541162416439372)) (leaf 48929945346057)) (.fork (leaf 58384725) (leaf 127008827564131))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 8 16 7 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 138004616012003)) (leaf 435857973953)) (.fork (leaf 55024167) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4489729) (leaf 1030033819615609698666218192928)) (leaf 473846227747)) (.fork (leaf 57662313) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 141304358904001)) (leaf 456932729593)) (.fork (leaf 56187573) (leaf 102815008776219))) (.fork (.fork (.fork (leaf 53598585) (leaf 1267728283084220674327277469824)) (leaf 66528037642343)) (.fork (leaf 43756789853) (leaf 132505178579145))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 134702591025205)) (leaf 48185458718)) (.fork (leaf 54303183) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4440573) (leaf 841863304062557165278745624596)) (leaf 464449839883)) (.fork (leaf 56711925) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 139105067032699)) (leaf 443375084243)) (.fork (leaf 55417431) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4538829) (leaf 1129071441200555326253214793800)) (leaf 33538661785629)) (.fork (leaf 58384665) (leaf 125907840344261))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 138003542139035)) (leaf 53823291506)) (.fork (leaf 54860307) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4489633) (leaf 990414902064898750246649135120)) (leaf 472235418401)) (.fork (leaf 57465681) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 141304224768221)) (leaf 455456154355)) (.fork (leaf 56122029) (leaf 99517815234611))) (.fork (.fork (.fork (leaf 53385567) (leaf 1228113899115946189564484649072)) (leaf 66526426865689)) (.fork (leaf 42548682827) (leaf 130307766132963))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 137997233119291)) (leaf 51407077454)) (.fork (leaf 54532587) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4465183) (leaf 931005867666333557036501762104)) (leaf 467537224469)) (.fork (leaf 57088803) (leaf 114912858284177)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 140204578857083)) (leaf 452368769771)) (.fork (leaf 55794309) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 5014111) (leaf 1138976170883411369896697167948)) (leaf 56628540203047)) (.fork (leaf 58384767) (leaf 129207851573347))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 138005018599603)) (leaf 437603017411)) (.fork (leaf 55089711) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4506085) (leaf 1059748007188411278803332268172)) (leaf 476933612333)) (.fork (leaf 57990033) (leaf 123709085556937)))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 141304358985975)) (leaf 458543538941)) (.fork (leaf 56351433) (leaf 105015105871919))) (.fork (.fork (leaf 53926305) (leaf 67623924949019)) (.fork (leaf 45099130993) (leaf 132507057627309))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 13 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 132507057823917)) (leaf 45636067449)) (.fork (leaf 53942691) (leaf 67624059232283))) (.fork (.fork (.fork (leaf 4440461) (leaf 693292364427837485998026178580)) (leaf 458677773053)) (.fork (leaf 56367819) (leaf 105015105904687)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138005152948451)) (leaf 440421933773)) (.fork (leaf 55204413) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4522421) (leaf 1064700371882249584611865968782)) (leaf 478275953455)) (.fork (leaf 58006419) (leaf 124801751244899))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 137997233119323)) (leaf 51809779796)) (.fork (leaf 54548973) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4473219) (leaf 945862961526514563876414799934)) (leaf 467671458581)) (.fork (leaf 57105189) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 140204713140347)) (leaf 452503003883)) (.fork (leaf 55810695) (leaf 96218744217647))) (.fork (.fork (.fork (leaf 5021748) (leaf 1163737994057491022557568221270)) (leaf 57731273482279)) (.fork (leaf 58399683) (leaf 129207986053219)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 134702859460661)) (leaf 48453926946)) (.fork (leaf 54319569) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456849) (leaf 841863304062557166928214392852)) (leaf 464584073995)) (.fork (leaf 56728311) (leaf 107212249784323)))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 139105067163771)) (leaf 443509318355)) (.fork (leaf 55433817) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 4555177) (leaf 1129071441495703231432567619656)) (leaf 34638307647519)) (.fork (leaf 58384669) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 138004481400955)) (leaf 54494462076)) (.fork (leaf 54876693) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4489645) (leaf 1000319630567095617528907464724)) (leaf 472369652513)) (.fork (leaf 57613155) (leaf 121510599237781)))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 141304224768237)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 100617059377319))) (.fork (.fork (.fork (leaf 53401953) (leaf 1228113899115955198964373258352)) (leaf 66526426882073)) (.fork (leaf 42686259806) (leaf 131404458745903))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 133606032564323)) (leaf 47245819920)) (.fork (leaf 54139323) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4440525) (leaf 762606125262424593148619816980)) (leaf 461765157637)) (.fork (leaf 56531679) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 139104664461493)) (leaf 442032743119)) (.fork (leaf 55269957) (leaf 88521357615247))) (.fork (.fork (.fork (leaf 4538755) (leaf 1109271653573446052925511303232)) (leaf 13745036271621)) (.fork (leaf 58203051) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 138001394393243)) (leaf 52883652708)) (.fork (leaf 54712833) (leaf 70926889607277))) (.fork (.fork (.fork (leaf 4473317) (leaf 990405230067978467210733617168)) (leaf 470758843163)) (.fork (leaf 57285435) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 141303419363537)) (leaf 454113813233)) (.fork (leaf 55974555) (leaf 98416693764227))) (.fork (.fork (.fork (leaf 53002939) (leaf 1208304440598833875863278780520)) (leaf 65427854876711)) (.fork (leaf 39729766433) (leaf 130304812884013)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 134706081079523)) (leaf 50601672770)) (.fork (leaf 54483429) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4456897) (leaf 931005867666333555936184696888)) (leaf 466194883345)) (.fork (leaf 56908557) (leaf 114909770817677)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 140204578398331)) (leaf 450892194535)) (.fork (leaf 55630449) (leaf 96217938911367))) (.fork (.fork (.fork (leaf 4563499) (leaf 1138976170440675999679115264076)) (leaf 53328528777241)) (.fork (leaf 58384737) (leaf 128108474212521))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 138004750229731)) (leaf 435992208065)) (.fork (leaf 55040553) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4497955) (leaf 1049828770395719859609753681960)) (leaf 473980461859)) (.fork (leaf 57809787) (leaf 123709085196433)))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 141304358904033)) (leaf 457066963705)) (.fork (leaf 56302275) (leaf 103915459813421))) (.fork (.fork (leaf 53746059) (leaf 66528305913909)) (.fork (leaf 44025258081) (leaf 132506252353681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 133605897822307)) (leaf 46574649350)) (.fork (leaf 53975463) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440493) (leaf 742796666782183246296282071052)) (leaf 460154348287)) (.fork (leaf 56498907) (leaf 106113677910161)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 139104127393965)) (leaf 440690401997)) (.fork (leaf 55237185) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4522457) (leaf 1084492905179650891422031331382)) (leaf 7147429601283)) (.fork (leaf 58039191) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 138001260044443)) (leaf 52212482138)) (.fork (leaf 54680061) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4473269) (leaf 965653078595662189055595044870)) (leaf 470490374939)) (.fork (leaf 57252663) (leaf 117111747322053)))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 141303419248833)) (leaf 452771472107)) (.fork (leaf 55941783) (leaf 97318390276241))) (.fork (.fork (.fork (leaf 5218380) (leaf 1193447346517305449837751713954)) (leaf 62125695688749)) (.fork (leaf 39058595863) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 134705544192197)) (leaf 50064736314)) (.fork (leaf 54352341) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4456873) (leaf 911196409186092210183895384112)) (leaf 464852542219)) (.fork (leaf 56875785) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 140200686117039)) (leaf 443777786579)) (.fork (leaf 55597677) (leaf 96210556149799))) (.fork (.fork (.fork (leaf 4555235) (leaf 1134023806189564056888371396682)) (leaf 40133852209157)) (.fork (leaf 58384695) (leaf 125909316690019))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 138004481728683)) (leaf 434381398715)) (.fork (leaf 54909465) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4489713) (leaf 1030033818471898054197563752480)) (leaf 473711993635)) (.fork (leaf 57645927) (leaf 123708011454609)))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 141304358772929)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 102814740275227))) (.fork (.fork (.fork (leaf 53582199) (leaf 1257824460501553204927940493436)) (leaf 66526963769429)) (.fork (leaf 43488321625) (leaf 132505178579089))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 134702322065461)) (leaf 48051224604)) (.fork (leaf 54172095) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4440549) (leaf 767577834835439091427274276902)) (leaf 464315605771)) (.fork (leaf 56695539) (leaf 106115691372719)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 139105066770555)) (leaf 442301211343)) (.fork (leaf 55401045) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4538825) (leaf 1129066605497276867736515969096)) (leaf 30238650343447)) (.fork (leaf 58383297) (leaf 124808194449539))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138003407790235)) (leaf 53689057392)) (.fork (leaf 54843921) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4489627) (leaf 990414902064898750246514917392)) (leaf 472101184289)) (.fork (leaf 57449295) (leaf 120407194820635)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 141304224686273)) (leaf 455321920243)) (.fork (leaf 56007327) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 53205321) (leaf 1228109365533442170262822191216)) (leaf 66524279119897)) (.fork (leaf 41743278143) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 137997098901595)) (leaf 51272843340)) (.fork (leaf 54516201) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456943) (leaf 931005867666333557036501631032)) (leaf 467402990357)) (.fork (leaf 57072417) (leaf 114912724066501)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 140204578791547)) (leaf 451160662759)) (.fork (leaf 55777923) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 5014110) (leaf 1138976170883411369896696709196)) (leaf 53332555767837)) (.fork (leaf 58384761) (leaf 129207851311203))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138005018534011)) (leaf 437468783299)) (.fork (leaf 55073325) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4506025) (leaf 1049843277800734667185862017064)) (leaf 476799378221)) (.fork (leaf 57842559) (leaf 123709085556881)))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304358985967)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 105014166282395))) (.fork (.fork (leaf 53778831) (leaf 66528440279127)) (.fork (leaf 44964896879) (leaf 132506789388457))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 132507191861423)) (leaf 46173003905)) (.fork (leaf 53959077) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 4440469) (leaf 703197093815532109814848192524)) (leaf 458812007165)) (.fork (leaf 56482521) (leaf 105015642808479)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 139100905971885)) (leaf 440556167885)) (.fork (leaf 55220799) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4522433) (leaf 1079557465668652625655670014100)) (leaf 478410187567)) (.fork (leaf 58022805) (leaf 124802288115811))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 137997233135739)) (leaf 51944013910)) (.fork (leaf 54663675) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4473257) (leaf 955748349207967563039883952259)) (leaf 467805692693)) (.fork (leaf 57236277) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 141302345244833)) (leaf 452637237995)) (.fork (leaf 55827081) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 5021876) (leaf 1168690358751333830316596068440)) (leaf 61029808201775)) (.fork (leaf 38118957065) (leaf 130303738617901)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 134705544077493)) (leaf 49796268086)) (.fork (leaf 54335955) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456865) (leaf 871577492225609516479488393248)) (leaf 464718308107)) (.fork (leaf 56859399) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 139105067229307)) (leaf 443643552467)) (.fork (leaf 55450203) (leaf 96210421899303))) (.fork (.fork (.fork (leaf 4555181) (leaf 1129071441495734758279226654792)) (leaf 37933755179011)) (.fork (leaf 58384693) (leaf 125909316427875))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 138004481663099)) (leaf 54628696190)) (.fork (leaf 54893079) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4489665) (leaf 1015176725534081272640691126410)) (leaf 473577759523)) (.fork (leaf 57629541) (leaf 123705863954577)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 141304224768245)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 53565813) (leaf 1252872095844639916863203786938)) (leaf 66526963769369)) (.fork (leaf 42951385169) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 133606435217507)) (leaf 47380054034)) (.fork (leaf 54155709) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440547) (leaf 767577834835439091427274178582)) (leaf 463107498759)) (.fork (leaf 56548065) (leaf 106115691307167)))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 139105066262651)) (leaf 442166977231)) (.fork (leaf 55384659) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326301760)) (leaf 29140078338053)) (.fork (leaf 58219437) (leaf 124807926014083))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 138001528610971)) (leaf 53286355050)) (.fork (leaf 54729219) (leaf 70927023808609))) (.fork (.fork (.fork (leaf 4489617) (leaf 990414902064831194602836918288)) (leaf 470893077275)) (.fork (leaf 57432909) (leaf 120406926319643)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 141304224555201)) (leaf 454248047345)) (.fork (leaf 55990941) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 53188935) (leaf 1223161534459014884902752075886)) (leaf 65427989127267)) (.fork (leaf 40132468775) (leaf 130306155323589)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 137997098901563)) (leaf 51004375112)) (.fork (leaf 54499815) (leaf 69825498701903))) (.fork (.fork (.fork (leaf 4456937) (leaf 931005867666333557035696324664)) (leaf 466329117457)) (.fork (leaf 56924943) (leaf 114912724066449)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 140204578660475)) (leaf 451026428647)) (.fork (leaf 55761537) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4972718) (leaf 1138976170883397857448144502860)) (leaf 53328528793625)) (.fork (leaf 58384753) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 138005018271867)) (leaf 437334549187)) (.fork (leaf 55056939) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4506001) (leaf 1049843277505555235159850156072)) (leaf 476665144109)) (.fork (leaf 57826173) (leaf 123709085524113)))) (.fork (.fork (.fork (.fork (leaf 4424193) (leaf 141304358985951)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 103916265447477))) (.fork (.fork (leaf 53762445) (leaf 66528440279095)) (.fork (leaf 44562194537) (leaf 132506789159081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 133605898084451)) (leaf 46843117578)) (.fork (leaf 54122937) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440501) (leaf 757673105447744466510940487698)) (leaf 461630923525)) (.fork (leaf 56515293) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 139104127590573)) (leaf 441898509007)) (.fork (leaf 55253571) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4530727) (leaf 1109252612881106658073752371264)) (leaf 11545476112387)) (.fork (leaf 58186665) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 138001260109979)) (leaf 52615184480)) (.fork (leaf 54696447) (leaf 70926889607261))) (.fork (.fork (.fork (leaf 4473315) (leaf 980510172086854270676569718796)) (leaf 470624609051)) (.fork (leaf 57269049) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 141303419314385)) (leaf 453979579121)) (.fork (leaf 55958169) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 52822711) (leaf 1198399711211152762293703704676)) (leaf 62129856897071)) (.fork (leaf 39192829977) (leaf 130303739125805)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 134705812644067)) (leaf 50467438656)) (.fork (leaf 54368727) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4456879) (leaf 911196409186092210184164016176)) (leaf 466060649233)) (.fork (leaf 56892171) (leaf 113812943986823)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 140203907735727)) (leaf 443912020691)) (.fork (leaf 55614063) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4555259) (leaf 1138971334737397541162416439372)) (leaf 48929945346057)) (.fork (leaf 58384725) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 138004616012003)) (leaf 435857973953)) (.fork (leaf 55024167) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4489729) (leaf 1030033819615609698666218192928)) (leaf 473846227747)) (.fork (leaf 57662313) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 141304358904001)) (leaf 456932729593)) (.fork (leaf 56187573) (leaf 102815008776219))) (.fork (.fork (.fork (leaf 53598585) (leaf 1267728283084220674327277469824)) (leaf 66528037642343)) (.fork (leaf 43756789853) (leaf 132505178579145))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 134702591025205)) (leaf 48185458718)) (.fork (leaf 54303183) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4440573) (leaf 841863304062557165278745624596)) (leaf 464449839883)) (.fork (leaf 56711925) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 139105067032699)) (leaf 443375084243)) (.fork (leaf 55417431) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4538829) (leaf 1129071441200555326253214793800)) (leaf 33538661785629)) (.fork (leaf 58384665) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 138003542139035)) (leaf 53823291506)) (.fork (leaf 54860307) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4489633) (leaf 990414902064898750246649135120)) (leaf 472235418401)) (.fork (leaf 57465681) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 141304224768221)) (leaf 455456154355)) (.fork (leaf 56122029) (leaf 99517815234611))) (.fork (.fork (.fork (leaf 53385567) (leaf 1228113899115946189564484649072)) (leaf 66526426865689)) (.fork (leaf 42548682827) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 137997233119291)) (leaf 51407077454)) (.fork (leaf 54532587) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4465183) (leaf 931005867666333557036501762104)) (leaf 467537224469)) (.fork (leaf 57088803) (leaf 114912858284177)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 140204578857083)) (leaf 452368769771)) (.fork (leaf 55794309) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 5014111) (leaf 1138976170883411369896697167948)) (leaf 56628540203047)) (.fork (leaf 58384767) (leaf 129207851573347))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 138005018599603)) (leaf 437603017411)) (.fork (leaf 55089711) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4506085) (leaf 1059748007188411278803332268172)) (leaf 476933612333)) (.fork (leaf 57990033) (leaf 123709085556937)))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 141304358985975)) (leaf 458543538941)) (.fork (leaf 56351433) (leaf 105015105871919))) (.fork (.fork (leaf 53926305) (leaf 67623924949019)) (.fork (leaf 45099130993) (leaf 132507057627309))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x1426000800b0006003c0038013065e0cc41e083c3040e08241078231006e078415f81c30a0e082c28483d307ba10141c9834d045208ac1178219040a0adc07381b5046a0aa411c81a7047e0a8407b819701fa063c1258189021605fc0898175023a05ac0938161026209cc09d8151028e098c09e821502660cdc094820d023e091408a810d04991426000800b00120054001800f000e004c197833107820f0c1038209041e08c401b84fd033206440c5818102ee05b40b1850102a6052409f81350256048408b850501ea03ec12485070416084412b8253049a044c08e8127026204ec2848215083e0cdc1068245048603dc125823f04aa08e408a8235023e039c094820502660e3c09e8219028e140c0a8845b087a10cc1398233045e08ac0b082c302d60af40ba81c102fe0ad40c481b3031e0a9c0cb81a503391426000800b00120054007800700260014008832f06620b1416382d305aa0f5c00b80e5040e082410781e309f2038407181f106da036c1b384fd033206440c5818102ee05b40b1850102a6141407a850704160994131813d02a209ac099821702520e1c08f811504aa092c07e824301ee083411f82cf047208d4073820506be0e3c25c821900da0254139807d013e058413e805d00ce0224046816b0506086c2598175043a10bc21e8433085a05fc14484e503120fb41e783d9031e137c2738299077e1034209822704420bcc16c82dd0922120c026805700a1141e000800b0006003c10784fd0332141407a80fb04920dd41d5834f0722084410c82530a06044c09e811d0266049c0948131023e04ec08a82550496090c1068337067608541128263052605440c4827302fe05840ba816a8a0b0004005832f0662081c10480e9046e03c411e8239041608d419980e70409140e001800f09fa06640c8818b030205dc0b681630a02054c0a3826502a20854139833f02c208940b5829302ea06240bf44fd800e004c1e083c3046200dc0f082bf038613f4115840b07c208bc11482b7054606d40d781a889ff00040058009002a001c0098231006e0f4c1c984ff045208640e082a104e20af40cb815f058605a41198173084205f41128291030d14060ac827502c208640b584fb02ea065c0bf818f031113f60cf84fd034d13fe000800b000e004c1e083c307a60f742028393045208ac1178219056a09c40d9815f054e05a40d28173053e05f40ca818d030d13f60038013078608c401b81e1057e070c0de81b705560aa40d481b505460adc1148409045d13ee003801307820f0c118803703c20afc0e183d507be101c114822b045e0a8415b81a7036a0aa227cc0df01b9) (ReplayFast.packedGroup 3 0x54001800f00220cbc19880170036007407282070412083c0f181e709f2038c0f8836d01b60d9c27e81990a0a03d407d82490a0e082c284842908560ebc27f821104a6044c08e8127026204ec0a280fd048603dc106823f067608e411282350526039c0c4820502fe0d7c1c78175043205ac0b0827304d2085c1c384b9014602e405780b30996131c23181e9096913fe000800b00120054001800f000e004c197833107820f0c1038209041e08c401b81e1057e070c283820b0a12116421d8431075e08bc11582b7036a0aa40d3834d09fe08140a780e7028a08d409d8239026208fc09380f7023a03f4089810b0495)) (q (ReplayFast.packedGroup 2 0x57c0b4817302fa061c282818902fe05d40b5816104e608641c784fb040a065c0738291046a089411c833b047e083412280f68a0b002400a8003001e001c00983c1078608c401b84fd0332142422c843b08620ebc117822b031e0a4c0cb8225033a10840d28233054e0b0c0d982bd03820ad227cc0010016) (q (ReplayFast.packedGroup 1 0x62c0c0817702da058c2808153029204fc09a812b0242045c283820b0a120ebc27f821104ae093427c824b04aa045408f8129026604f40a3815102ae) (ReplayFast.packedGroup 0 0x40058003001e0cbc19882070412083c27e81990322))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1000000000000000000002005001040012000090000010050000010442010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002005001040012000090000010050000010442010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x591)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x2020220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x78415f81c309fe06a428b82110a4608ac20583df07c208bc10c8229056e142413882a3036a0e540af81990a3e08740c4828102fe05d2291c0010016003c0038013078608c401b81e1057e070c291850b0a3201f410b805d04d212cc1c8821904e605840b5817502fe06242908229081208bc28782b70369148e0038013000a00441e18231006e078415f81c309fe06a41ca8379043a09fc0b9817d030e148c11482a3033206440c5818102ee0a0c0b0815902a614840c4817f02ea0a040af82710432101c28e822f056e06d2290c18f0a42065a291c00700260f0c118803703c20afc0e18409045e0adc0da85128a43002400a800700260f0c118803703c20afc0e184ff03520a8c1508199034e0a4c1548225036a10840dd82b7038208bc15e845f058608ca28bc0010016001c0098011078608c401b81e1057e070c27f81a907a60f742028393045208bc10c850d05460adc138807d033206d40af850b0a3e0e540c4821d02fe05d414045058002002c19885050a2e08441a7820a8a3f002400a800700260f040c78503032e1174150822b0552069a28ec0010016000c007800700260cbc19883c1040e083c1ef838f072208ac102820b0552039c0d38235054203b40cb823d052203d4112833b067e083410a824304ca092c09e825502660454094811e8a3700040058009002a000c007800700260cbc19883c1040e083c21983ab0456082c15481a70542065c0c7818902fe05d4140815f02ae054428b814f04e208641c78393040a0844073823501da08f407a80fb0a22092409d82530262044c093811c8a2f00040058003001e0cbc103820f028a141409d821102620d340938205023a039c0898235021603b4125823d01ea03ec1218249041a042419b8111042a046c1308125027204ba289c00b00120054001800f000e004c00882d507820d9400b80e500660034118803703c6080427c80e101c607c4176836d01b60f841ea83d30456086410882a90a0a069c0a7819f04e206640af81910502062c0ba818102fe0a240bb81890506063c149816104f6065c14c82730436067413483d9034a085c1538387036612f415a806d012a028c0e0807d013e02e415e805900ba021c04680ab039a0b0c0eb81dd0a26116c1d5823309460c7c1ab84af076a089c179832b093a103417c84e707a20882289c00100160024001800f00220b1c16984f901c2038c1b684b3044a0d041b48307060a130c2068413091e0882287c003001e001c00983c1041e141c079850904560aa40d3819f033206440c5818102ee05b40b1850b00fa016402e80670a1e0f541e98219042209d4282814f04e2144c28b8519042e09a4139816102d605d40bf81890526089419d833f041a08541208263049204ec12981310226049c08e451980220d9400b80e503c613e407181f106da036c1c383890a32145425f835d010a12ac04f80908a3300441b2801701ca078c27c80e303e20db406d836306c212e425580a3017202aa28bc01105aa0d9400b80e503c613e407181f106da036c0a8826b04e6085c13e83870712086c1ec84bd012a028c04f80b9010a02ac25f83610955144e00580150006003c00882d506ca005c072800d03c613e407181f106da036c21783ab085a128c1ab835f09560244055809f0172022405184dd097608741ec828304f6086a287c00100160054001800f000e004c197833107ae081c10782290542065c0c7818902fe05d40b5816102b2143c21783ab085a082c289821909ca09cc1e283c7069a0814073823501da08f407a80fb04920424088811b024a04bc09c8515042e09a40a28261027608540988337024e083408e82430226042c125451580220d9400b81e309f2038c1b68387071212e425f8095013e0212289c0010016004c008832f06ca005c0728207041e078c27c80e303e20db406d83c9071e0e4c102821101ce08d4076823d01ea03ec1248253022604740938131027614440a8826b02ae085c0af83890502087426d8089019e027c06c809101a612ac1b084be8a23000c007820f028e098c09e821502660cdc094820d023e090c08a82550495143e000800b001e12cc1c8850c8a1700441b2801701ca078c27c80e101c607c41b680db00d601b428584ab06f60d7425c450d8002002c007800700260f5c02e806709660d3c272450b80220d9400b80e503c613e407181f106da036c035806f09560d8425f450980120054003801300220d9400b80e503c613e407181f106da036c27f81a908ba10cc1ef83dd07c210d410c821104520a8c0cc8503031205fc0ba816b02c209cc2828269042e0e1c1c484bf010a027c048809509560d7425c4505841e141c07981450a0a04ec124813104a6049c08e81128a0f0004005832f0662081c07480eb01de08ec076820b046a0ccc07382048a0b000c007820f01f20904123820d04a20cdc0888215023609840928139025d140e0048015046200dc0c78293032e08941508421034e08cc0d682c303660af40e082b48a030b541fa83f3043a086c141827a89ff001c00983c1078608c401b81e1057e070c0de81b7035e0aac0da822b056e102c11744fd80220d9400b81e309f2038c1b684b90986025404f808689f70054007801106ca13e4071836d00d6024403e809f00ba02142598429084a12fa27cc0df01b9) (q (ReplayFast.packedGroup 6 0x1464112828f07c60ffc0ca829f034a0a9c0d982af056a08b40e082f705ce0b9415e81cd0586076c119832d092d13ee000800b000e004c1978207041e13ec10e828102be09c40a78145027604c4093811d0226042c125850704220f4c1a68229040a0a840738197046a148407680f50479141e000800b0006003c008832f058e0d9400b801900360074072802f006600d4103820f046200dc0f181e7040213e407080e303e20bb41b680db0a0e03cc07c824704a2094c0888249023603ec120812501ea0834097823d067604e412d80ed044a050c11a814d04ce039c1378217040a05741c3835706be09fc25c8173050a01b4051817d00fa02e40c3805f00c202ac05980b70522130425784cb032e0a640fe81e9076a080c0ce822709ee06941798403054e087c0d982b503820af40e682c3039e077c1198481063e0c6c0f284a1062e131410944fb8002002c008832f040e083c1ca84fb04520a840cb8517030e05f40b9816902be09c40a78145027604c4093811d02261454108850b04a60e3c124820501f6039c07a8235047a03b228ac0010016004c008832f06ca005c0198035040e083c0f1820109f2038c1b683c5069a0814073823501da08f407a80fb04920424088811b024a04bc09c814304ce085c1c3851909720ffc05180b9015602cc05b84ad09960ed410184f68a2f002400a8231006e06341488195044a0a7c21081a504660a9c16181b3057a070415a450b8016001c009801107ae0d9400b80e5001a078c27c81f101b6139403380d500fa036403580c909560d5c25144fb8016001c009801106ca005c072800d03c613e40f880db07aa0f4c1f684fb0a1612ac03e835700b2128a281c0010016001c0098011065e0394103820f09f207c406d850701e603e412385030a460f541e98219042209c4128814f0222051408d813b024a04c40978127027204740a18113029a099c129826f042e092428b80fb043a03d41ca83ed047a1454076835f046a039c102450d801200541188037031e0a4c0cb8225033a10840d28233054e0b0c0d982bd03820ad228bc01105aa0d9400b8033006a078c10084f901c60db4291828104e209e4133821b042e0eec1f983d9070e12f405180b9016602dc265820309ed140e000800b000e004c008832f05aa0f5c1b280e5005e081c10784f903e2036c1148503054206240cb817f02ea148c0ab8151028e04f40998129023e045428b821904e2053c0a2813b0262049c08e81130216092c286821b073e0e6c1f9821d0a4203d411e80ed046a039c102835706be0d34272808b013e025c04e84c103fa13aa290c003001e083c07d824304920834084833b0222089408d8291024a061c097817d027205cc0a1827f029a0574137450d8002002c001800f065e081c107850d04220d3410280e7046a03b411e80f501f6090c124820d02120cec088822502360a440928187025e05f409c8173028605a40a6827904dd1436001800f041e141c07980f9048e094412981110492046c1208125041a04bc19d8139044a050c148814d030e09bc0be827902e605a228bc0010016000c007832f05aa081c107838f0726081410880e704aa08d412580ed047a03d407d824304920834129833b0226089408e8291024e061c098817d027605cc0a28169029e05540ae827904fe086c1cd821c89ff00040058015001e001c009801107860f5c1b2801701ca00b40198231006e078c10081e1057e070c27c80e303e20db406d84ff035214140a7815502ba145c286822905460664290818902fe05d40b5852302c2055c138815904d208640a9821707be101c1c88393070e0e2411784b304220adc02e80cb036a01f406c851d00da01cc03c80d7030e12f425c84f302fa07ec1bf8173099609fc23b821d073613a2291c52302bd14860048015000e004c1e083c30a4208ac22e840b0a0608ba291c2d502d60a0413d821d0736086a286c003001e001c00982d507820f0c1078231006e078415f81c30a0e03cc1f0840907aa0f4c115822f0432084415b8271036a057c15481a7033e06640c8818b030205dc0b6850d043a0e6c10d827d04f609cc0b5815102ea05fc0c48293044a0cec19f820d042a090413182490276094c0988113024e0472286c003001e083c28380f305020a0c0ba816102fe09cc0c481510526089419d833f041a08541208263049204ec12981310226049c08e4517802a000c00780070026001400883c10786083c118803703c20afc0e1850701e6145c21b83e507d208ac286817502fe0624290822908120f541e983ed045e0864108821d056e06d415481a7033e06640c88293031608940c0833b067e05dc1068215050609040b0824904e6094c0a8811304c6047409d8131024d14360038013002205ac0b0815902a614341ea83ed04320874138828102bd1436000800b001e001c00983c3046200dc0f082bf038613e407182290a1a101c1c88393045e12cc10882b700ba06d403e851d0a46061c1c3817d042e05cc134816902be055a286c00b002a003c009801106ca005c07281e309f2038c0f8836d01b608641398269042e0e1c291807d00ba14342598441087e0d0427e84c306ba021c255809f0121148e0088365002e03940f184f901c607c41b680db00d601b4255835d0971145e003801300220f041e18231006e) (ReplayFast.packedGroup 5 0x9002a000c0078007002600141e083c3004a08c401b81e1057e070c27f845b087a10cc1d7822f0456141415b814f036a0aa40d3819f033206440c5818102ee14440f9851b04520f5410c82710a4614040ba817f0312063c0cb819d034a0a9c0d982af056a08b40e082f705ce0b9415e81cd0586076c119832d0929146e00480150006003c0038013000a0b541e083c3004a08c401b81e1057e070c27f843d08660ebc117822b0a0a0adc0a781b502aa0aa40d3851103e60a8428d8197043a063c1cd83a1077a0fd40c4821b02fe09e40b48173050a05f410f818705c606340ca8297053e089c0d282a703660abc15a822d03820bdc1728321057a12540ed81cc8a23002400a8003001e001c009800500220f041e18231006e078415f81c309fe116c21e8433075e08bc1158505056e053c0da8511043209c40af816902e605f40c3818d032a13e41e982290a360a7c10e81a5072a0a9c28781b3055e0f8c1ff82b5045a070417b82e705ca0af40e682c303b608cc196849689f3002c00480150006003c0038013000a004416a83c107860d9400b80e5001a08c401b81e303c20afc0e184f901c607c41b680db09fe10f421983ab075e08bc1158505056e06d415481a7033e06640c8818b030205dc285850d043a0a0c0b0827b04e6086c13483d9042e0e1c1c484bd0a2601b405183e500fa02e402c80ab09460d5c255450d80120054001800f000e004c00883c3046200dc0f082bf038613fc21e83af045e0adc0da839507da143a285c009002a000c0078007002600441e18231006e078415f81c309fe10f421983ab075e08bc15b81b50452142c28d839504391446000800b00120054001800f000e004c008832f06620f041e18365002e0394103820f046200dc0f181e1057e070c27c80e303e20db406d84ff085e10f421983ab075e10b4117822b04160adc0da82a9034e0f241ea838f072608a410282110542146c0738197043a08d40c7839509ae03b40c48089047a05fc04f80f502ea024404a80fb02d612ac124816106ba094c0ac84b902260e1c08e8217024e09ac0988511027513fe000800b00120054001800f000e004c0028011065e0cc41e083c3040e083c118803703c20afc0e184ff085210ac22c843b08620dd42138425045e08ac10582b7036a0aa40d3819f033214340c4817f02ea140c27d821907aa0e3c1c98229040a084415080e7032e08d428b80ed030e08f40be80f502e603ec0b4824902be094c0ab811302a204740a38127027a04c4099813b0252051408f814f04d204540aa821704aa0574125816704fe090c0b8821d041a05ec1ca833b030a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x1000000000000000000002005002040012000090000010050000810442010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002005002040012000090000010050000810442010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x591)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2020220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x1414115821904de0574283820b0a1208bc15b81b50552069c0cf81990322062c0c0817702da058c13a850d02e605f40c385110452139428582a100ce0354112819700fa03641d7818f00da032410a8189094609840bf835f02ea12e40b5838702c2085c13982688a2300040058009002a000c00780070026004419782c9066a0ce41e0801701ca081c106823101d2078c27c80e101c607c4176836d01b60d9c282822b0a2210bc22d83af085a0854130814f04e2057c27e8513042e0e2428a827302a2098c09d825b0262049c08e811304a6040c12180f5047a03b411b82350412039c102835f09720254051809f0172021404480b3016e145c10e828102ea05fc0c4818f032e0a640ce81a5054e06cc27d82b5063e0c7418a81c1057a07340ea81df0a1e0e3410982cd05be122a28bc01101ca00cc01a820109f2038c0f8836d01b60d9c1ca84bf09ba0e041de83f50996080c27b4515800e004c00882d50782005c00d80e50066078c0f3820109f2038c0f8836d01b60d9c282822b02c209f40b58283043605d410e83d902fe0f3c25e8189012a028c0c7809f0172065c14c8089015e02cc05b819d09be06941df83f707360a9c11381b305b613ec25a832b09ee1322289c0010016000c0078011065e0b2416a8335002e0394103820d01d2078c27c80e303e20db406d836704d209ac139826302c209f409d8283043604c410e83d9024e0f3c25e811d012a044c04f82530112040c26f8243073603d4104823d046d13f6005801105aa005c072800d03c613e407080e303e20db406d8367070e103c10b826904e6058413e8283043608741ec83cf09ce01dc046807d013e016404a84a306be12ea288c003001e001c0098335067a0f041068231006e13e407080e305da1414115822505260a440c48197053205fc0ce8175034a05ac1538161036609cc15a81510382051c15e813d039a0b0c09981d503be04a408f811504aa041412280f7047e14441c38373042e09a40a2825b04260bec16682df05a2122a288c0010016003c008832f05920b5400b80e5001a081c0f184f901c607c41b680db06ce144425e84b907b20d7c10d8205094609e4073805901420a0411a807d0172087411c806f015a0824259839509f91446000800b00120054001800f00220cbc1648335040e0834074806d012a028c03e809f0172017404280b3096613f4214842b08b208cc18f831d062a143c10b826704d209c40a2815f02760a04098821d024e0e5408e8209022608dc129823d0206090c07a450f8022039401a84f903e2036c1b384cb098e080c23184a10632089a286c00100160054001800f00220cbc16482d5066a0ce4103820d01d213e4071816904fe057c13c821d04e2086c0a78267028a098410b813b042a0e1c1c48131084a140c0938209023a08dc089823d04a603d408182428a17002c003801300220f5c00b80e5001a078c27c80e303e20db406d83670a0a08a427282a100ce03540cb807d01b20a4403680c9030e128c0be835f02e612e40b4838702be085c13882668a13002c00480150006003c003801300220ce419e83c1002e03940068231006e078c0f082bf038606f40db84f901c607c41b680db06ce141411582ab035210f421d8409044a0854259822904c2017405682a300fa02e40cc806d01420a4c251818906be05fc25c8175070e05ac10b816104e609a2283c00b00120054001800f000e004c0088339067a0f0400b801f01ca08c401b81e303c20afc0e181bd036e13e407080e303e20bb41b680db06ce141411582ab03520d041b48375075608541128261029e09c40af816902e605f40c38291032e06740d282a70366141c220845f081208a415182a10332069c14982a9031206d40bf81bb02ea07040b582bd02c20734161827303aa08cc0a88269063e0c54131821704b60e1c1c484c3010e027c04a84b906e207ac10982cd0915141e00a80070026004416a83c10786005c0728033006a08c401b81e30402078415f81c309f2038407181f105da0db406d83670a0a08ac11782b7056a06d415781c105520af40d381cd033e0a840ee819904520a4c0c4817f050e05d40b5816104f609cc10d826907b2085c1c38389097a01b404a80a300fa027c05c8069010e02cc27984c308aa103420984cb0442080c23b82ef045a0bdc24c45058002002c00480150006003c003801300220cbc19882c905aa0cd419c833d0786081c106823101d200dc0f082bf038613e4071850101e609040808437086610c420583df07ba0f8421a8225042a08bc10c821104520adc12881b5022206bc08d81a9024a0a8c097819902720a4c1308189029e05fc138817502be05ac140816104f60874139821b02a209a4131821702760e1c1c48131024e047408982530206090c07a80f10a06082411b8239047a08d410580e706660812281c0110592005c07281e309f2038c0f8836d01b60d9c1ca839b097e021404f8091012a12ac1ae84b88a030004005832f0662081c07480eb01de08ec076820b046a0ccc073820489ff001c00983c3046200dc0f082bf038606f40db82ab055206a40da82a3056e08a4204822e89fb0054007801101ca13e407181f106da036c1b38429084a12fa27dc009002a001c00983c3046200dc22d843d046608bc16182b5057a070227cc0df01b9) (q (ReplayFast.packedGroup 5 0xcb417b82e5057a125c0ed81cc8a1b002400a8003001e001c009800500220cf41e08231006e141411584f907c611641d7822505220a3c0c3819502fa0a7c0b981a504fe0a9c10e81b3055e0ffc15a822d03820bdc17382e5057a073416181db04660cb424b45078002002c28081110236049409781390722141c10c45018002002c001800f06620cd4106850101e6090408082510a1a08441a7820a8a1b00040058003001e0cbc19a8207041a140407982410202042412881030422090c1a680f5040a08f407380ed046913e6000800b0006003c0038013065e0cc419a8339067a0f041e18207041a08c401b81e1057e070c27c80e30a0a08ac28683c5078e0f4c2028393069a0d3c114822f0432081410582b701ce06d411a82a901da069c11e82a101ea065c121818f02060624084817f022205d408d816b024a05840978273027205440a1814d04de05742888387042e099c134827104c2057c10a8169075e05cc112817d0522061a288c0150006003c00882d506720cf400b801b003a03940f181e709f2038c0f8836d01b60d9c25c80950146027c05c8085015e02cc2888215085210ac1d782250522061c0be817302d209fc0af8279043a09c410d850304ce085c26584c708c607a425a45118006003c00882c9066a039410684f901c607c41b680db06ce0984131814f04d204ec13882170262057c1c48127050212fc08e821d072a044c104810b0472041411f824501ed1436000800b00120054001800f000e004c008832f06620b2416a833506720cf41e083c301ca081c1068231006e078415f81c309f2038c0f880db0a0203cc12081010a0a08ac10882510222046c092812f0272050c0a6850d07920f341ea8407071e0e44114822f040a082c15b80e7036a08d415480ed034e08f415080f5032e090c0c781030312094c0bf811302ea04740b5812702c204c40ac813b02a605140a7815502ba144410b83870712142c0b9817d030e06341488195052e089414f842f08b60ebc0d28215054e099413181b3027a054415a84fb0266055c0e0831f063a0c54094815f04f60af408f82810436073408a821d03be0954082824501ee08fc11c8209072a140c26d83810112143c04f80988a170054001800f05920b5419a8339041a05a413f815f04f208740ab821b02a2051c131813d042a04cc21281290a06047c10481150472095411f8105048a03da288c003001e0ce419e826904d6055c131815f042a05a41d78173044a05f414881868a1b00040058003001e001c009801106620ce419e83c107860f5c00b80e5001a08c401b81e303c20afc0e184f901c607c41b680db06ce) (ReplayFast.packedGroup 4 0x4bc09c851104320ebc281821502be0984138814e89f7002400a8003001e001c009800500220ce41e08231006e141411584f907c61404088811b024a04bc09c8511043213fc0cc82910526065c0c4819d02fe06940ba82a7050206cc157815f056a08b413881c105ee0b9c172814f057a09840e682c3042a076c22c8497065a08ca27fc00700260f04282822b033e13fc0d34503801200540038013000a00441e083c3046200dc0f082bf0386141411584f907c610f411782b7036a0aa40d38503043a0a040ba817f0312063c0cb819d0542069411482a7080206cc15782b509f608b40e0831d065a0bdc17282bd092e076c0e64503800e004c0028011078208c4282822b09f20f8c1ff83ed04520a7c0d282a703660abc15a84fb045a070418e832d05ee0b9415e849703b60732288c0010016000c007800700260014008832f06620cd419c833d07820f0c103820d046200dc0f082bf0386141411584f907c6141c10583d5080e0e3c1c98229045e081410882b701ce06d411a82a901da069c11e82a101ea065c121818f02060624129817f022605d408e8127026204ec0a2814f02aa05740b3817102f60614286821504c605440ab815f02d20a040b9821d02fa0ffc0c3818d05220654112829f034a0a9c0d982af056a13ec11681c1063a))) (q (ReplayFast.packedGroup 3 0x89414881970542069c15481b5056e08bc20285088a1b002400a8007002600441e083c3046200dc0f082bf0386141411584f90a02044408d8125025e04e40a1814d0a220864137815d02ce05c40bd818509fe08741f68229087608bc15b850d036a065c15481a7054113fe00480150006003c003801300220ce419e83c1078608c401b81e1057e070c282822b09f21404088811b024a04bc09c8143029a144410c826f02ba13fc0cc827f02e605f40c3818d032a140c11282910526065c0c4817f02ea0a040af8271029e098410a843b045e0adc27d81b508020aa411481a70541140e001800f06721404088811b024a) (q (ReplayFast.packedGroup 1 0x78415f81c30a0a08ac27c85010222046c092812f0272141c288821909fe08741f682290a1a0854130814f04e2057c0b4817302fa061c0c681950a06) (ReplayFast.packedGroup 0 0x1800f000e004c0088339067a0f041e18231006e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x1000000000000000000002005000040012000090000010050000810482000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002005000040012000090000010050000810482000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xcbc19882c905aa0f041eb834706ee0eb400b80e5005a00cc103820b046203a4075823b01e603e407f803703c608040f082bf038606f427c80e101c607c4176836d01b60d9c281822b049e043c08c8123025a04dc282821504be098c133813b04e204c40af812702d204740b9811302fa094c0c381030a021424106833b09fe089409c825905260a440978189032e04940bf811b02ea04440b5828104a209ec10e8101043603ec07a823d01da08dc11a820901ce0d6c1cd820509560d7c1a6838f00d602ac03e80b900ce028c25d84b903f60f641fd83730452139410982a108be0bec16f81a7055206d415881bb045a070415e81cd058607540ee8233065a0c5c24f836b09191426000800b00120054001800f000e004c008832f06620b2416a83c107ae0d1c1d6801701ca081c105823101d203ac11d80f3006e078c27c80e303e20db406d83670a0608ac1208243020203d4128823d022203b411b811b046a082409280e706b604bc102813906be0d341c7826104d209cc0b0827d02d60a0c10d8175043a0e6c0bf84ab031201ac055818f052601f405c8197044a019c051842109760f6411484e50542117c0d3823305520b0c0da82bd038206ea282c0010016002400a8003001e001c0098011065e0cc416482d507820f5c1a383ad002e0394103820b046203a4075823b01e6078c27c80e101c607c4176836d01b60d9c281822b067e0c0c20f833705fe0894106829304820624080817f04a205d4088816b023605840928273025e09a409c8145028604ec12d8267026209c4093815f04f604740b482810436044c0b9821d04a605f4081818704860a4407a8197047a06740768237034a08d410482a701ce0d6c1ca839b0366081425581b906be0d341c7806b015606fc03e80b90576019c05184bb09720f641b984e50426117c17d82df091a08cc0ea82c08a0700040058009002a000c007800700260044197833107860d1c1bb801701ca081c10580e901d608ec07980f901fe078c27c80e101c607c41b680db06ce13ec0d484370872117420583df07ba0f8421a822f04320844114824f0546043c0cc81190322048c0c5812d030204dc0bb816d02c609d42818505042e09ac28484b906f60dcc2858215066e141c1068187048205f4080817304a205a4088815f023609c40928267025e050c09c450b8016000c0078011068e039400684f901c607c41b680db06ce097c1318267027609c4098815f024e047408982530206140425f806f00fa016402f84a306b2142c1be84c08a0300040058003001e0044197833105920d1c1d68207041603a4280820d067613fc1128139052604bc0c4812502fe046c0ba81110502094410e8101072a03ec10480f5047a08da280c0010016000c0078011065e0cc41648347040e082c07480eb047603cc1208243020203d4128823d022208dc08d8209024a0e54097821d02720a0c130816104e609a2285c0010016000c0078011065e0cc4164834701ca081c10580e909f2038c0f8836d01b60d9c285810104a2044408d8125025e04e427f850104c2083404882690486027c13980f5010a058411e84bf050608dc10e83950411142e000800b0006003c008832f06620b241a383ad002e0394103820b01d203ac11d80f303c613e407181f106da036c1b380fb048203d4106823d067608dc1128209052606240bf8175050208741ca84bf0952021404f80908a1300040058003001e0044197833105920d1c1bb83ad002e03940068207041603a4075823b01e6078c27c81f101b60d9c03680a300fa02e402c805f0156128c1ac84c106fa0e0c2808139025e049408d811104a2040407d824101ea083411e8337067608dc10a82250412097c14984a904ce06241ca827102fe08740af817505011406000800b0006003c008832f06620b241a38377002e0394103820b01d203ac11d80f303c613e40f880db06ce050c27f8267041a09c4120815f020205a41288173022205f408d8187024a04bc283821504c2098c134825b04e6084c0b082df0506140410e80f5047a08dc10483950951141e00480150006003c1d68231006e0cfc20f822504660a441618197057a0a840e081a7056a06cc0d645058016000c0078011068e005c072800d03c613e407181f106da036c1b38387071612e4036807d00b2017c25183590981140e000800b0006003c008832f06620b2416a8347002e007c0728033006a0034103820b03c6080427c80e303e20db406d836706e20d7c1bf81eb040a128c0738059046a01f4076806d00e601ec11e80f501f6040412881110236049409781390286140410b83870712132c26384bd04060edc1c284f704120fec11c821b047e09f407b827302a2051c27e813d020a04cc12a8129023e0452280c009002a000c0078377046213e407082ed04ce09ac138814702be05a40b9817d030e06340ca829f034a06ac0d882b3037e0aec27f820d0486040c1298113023a049c098813b04ba098c109821505f60c0c20f82ff046612340ea82c089ff000c0078377075a0cdc19d8215044a09841498269031209cc0bf816102ea05aa27ec003001e0ddc07e82450206083412983370226085408e8263024e04ec09844fb800e004c1e083c3046200dc0f082bf038606f40db81af055606d411582b7081608ba27cc0df01b9) (ReplayFast.packedGroup 6 0x2c00a8003001e001c009801106ee0eb400b80e503c613e407181f106da036c1b385030a02085c1c383890716141c26384cb0692141410883c5078e101425c806d00fa017c03484c108fa13ca282c0010016002400a8003001e001c0098011065e0cc416482d507820d1c1bb83ad002e0394103820b03c613e407181f106da036c1b385030456140410b838707120e2c28282190a1608f407a80fb0202141c263834b06920e1410484fb031205fc0ba816b02c209cc0a88147027a04cc094811f022a094412a8111020a046c27e812501ee04bc11f8139047208d4073820506be0d3425c806d012a028c068807d013e02e406c805b00c6019c04180870112023405b80cd094a13fc10a833f083e0cdc1128509041a06d412182a90206069c1298113023a049c098813b028a053c138815f04f605a4140821b02e608741d3817d030e0a2c1488223032e0bc417e819d0542069411482a70a1a06ca27fc00100120054001800f000e004c00882c705aa0f041eb8347075a005c00d802301ca00cc01a800d03c6079c10084f901c607c41b680db06ce140c1158501042e0e1c1c4838b0a0a086428384c709960edc10184fb031205fc0ba816b04c2053c138815f04f605a414084ff043605cc10e820d072e0e9c0be833b030e0a2c112822305220bc417e8197033a069415381b30a1a1394220845f087e130c27b84b107f60fdc1ff83a509a60ec426f81ef09a91436003801300220f0c0728033006a08c410084f901c2038c0f882ed06da036c1b38501042e0e1c1c4838b0a0e132c101840907b20fb41e7822f09ce0ad420681c1093a0af40ee81cc89f7002400a8003001e001c009801107820f0c1d6801d01ca00d411884f901c607c406d83670a0608ac27d81990a02085c1c383890716141c26384cb03d20edc101818f0526065c14c8225033a089c1838309084206941798509054e124c0da81b303b20aa40e681a7057a0a840e08229056a102411745078016000c007801300220d1c00b80e5001a078c27c80e303e20db406d83670a02085c1c3850500e602cc03e80b900b2028c25c835f078a128a285c0010016004419782c9002e039410380e903c613e407181f106da036c1b38501042e0e1c1c4838b01da08dc11a820901ce0e1410284c706be02cc25c80b9014513fe000800b0006003c008832f06620b241a3801701ca081c10580e903c613e407181f101b60d9c2808217070e0e241c58505043205ac1408161043a09cc0a88263027604c4093811d0226094c081824301ea08f411b820906b60e141ca84c70952030c06380ba8a13002400a800700260f0c118803703c20afc0e181bb056e070411782bd08be0b0c11945058002002c001800f000e004c008832f06620b241e083c3068e0ddc1d6801701ca081c1058231006e078c0f082bf038613e407181f101b60d9c281822b0a02085c1c3838907160f54203838f072608a4117820504220adc07381b5046a0aa407681a7047a0a8407a819701f6063c080818904a205fc0888175023605ac0928161025e056409c81530a0a0834121810304a6044c08e8127026204ec0a2814f02aa0574284815102ae057c0b4828102e608740be81870522089419f821504ca04f40998129023e045412a8105048a03dc11f823904120d6c1c28395098e12a406180c701751426000800b0006003c008833105920d1c1bb83ad002e039410581e309f2038c0f880db06ce140410b838707120e2c0a38263027a0854099833f0252089408f8291022a061c12a817d020a05cc27e827f01ee087411f823904120d6c1c28395098e12a406180c701751416000800b0006003c008833105920d1c1bb83ad002e039410581e309f2038c0f880db06ce140410b838707120e2c19b833b042a089413082650522053c09e818702aa04cc0be815d025205cc08f816904fe04540af821d04aa055c082815109fa03dc11f823904120d6c1c28395098e12a406180c70175140627d81990322062c0c0817702da058c2808505043113ee003801307820f0c118803703c20afc0e184fb0352140c115819f0546069c11482a9081206d415b822e8a0300040058003001e001c009832f06620f041e1834706ee0eb4103820b046200dc0f082bf0386140c11583d5080e0e3c1c98229045e081410882b701ce06d411a82a901da069c11e82a101ea065c07d818f02020624128817f022205d408d816b024a05840978159027209ac280821504c6098409d82690262055c093815f023a05a4089817304a605f4081818704860a44106833b04491406001800f075a0cfc19b8225041a0a441218187020605f41298173022605a408e815f024e055c0988269028a04ea282c0010016000c007800700260cbc19883c107860d1c1bb83ad040e082c118803703c20afc0e18503045609d4135850504220f4c202834d045208bc10282b701ce06d411a82a901da069c11e82a101ea065c07d818f02020624083817f021e05d408c816b024605840968273026e09a4280820d0486040c084811102360494097813902860984133821504e20cfc0af822502d20a440b9818702f91406001800f06ee0eb419b833b042a089412f829104ce061c138817d02be05cc0b445058002002c00480150006003c00380130022))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x1000000000000000000002009000040012000090000010050000810402000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002009000040012000090000010050000810402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18345001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x2540518269013e02e410b8085015e02cc1c384bf098e0e540f484b48a17001c0098011002e03940f184f901c607c41b680db06ce1464285814f02aa05740b3817102f6061414781950a3608a41ea821904e2057c27f8169097605cc051817d0172061c05985008a37004400b80e503c613e407181f106da036c1b385190542140c14f829702ae06941138269054e085c1578387045a12e423280a3099602e4059450b8002002c28c8145027604c4093811d0226142c10c83930a12084407a82530a2e03ea28cc0010016002400a80070026001419882c70786106c0188033040213e407080e305da0c2c18982cb064a07fc17b82e705ca0c4424b803d008a0154020804900ae00e4021804f0912127c1b782fb090d142e000800b0012005400780070026004419783310846005c0728207006e078c27c80e303e20db406d83670a160f1c1e9834d069e08a4102820b0546039c0cc8235052603b40c4823d02fe03d40ba80fb02d60404281810704e2043c08c8123025a04dc28a850d085210ac22c8233058607240e182b7036a0aa40d382a10a2e0424088811b024a04bc09c8143029a099c137821702ba0e1c0b384b902e2028c0bd80b9030a02cc14784cb098e0a5c23182268a2f000c00781030492090c10783350419145600480150006003c008841b002e03940f184f901c607c41b680db06ce0ddc10a825f04ce085c1c38389071612e403680a300fa02e402f8069016613cc26584c708fa0d24260450b8002002c001800f000e004c008832f06620b241eb801701ca081c07481e309f207c406d83670422094c081850501ea1424285834706ee141c1058271047a057c11b8169041205cc1ad817d030e0a440cb851509fe08a427282a30542019c14c81a700fa089c154806b07660ac425783f90459145600a80070026004416483d7002e03940f184f901c607c41b680db06ce12ec03680a300fa02e40338069015602d427284f30a2608b415882a9034e067c0cc82990526089c0c483b302fe12bc0ba83bd05020872289c01105aa039427c81f101b60d9c22b840109da0fcc1fa821b043a0a0c13d450b8002002c0048015001e004419783310592108c20d801701ca081c07480eb006e078c27c80e303e20db406d83670a22082c11d823d01e608dc07c850f04120944088811b024a04bc09c8261042a10a42158459084a142c11982710586057c0e48169038605cc15b817d036a061c1548291034e065c0cf819d054206640d2822905260a9c27f8189055e12ec0bf822d012a05d4200809f0502021410e8395097d1446000800b00120054001800f065e106c103837506660854102826101ce04e411a812f01da0494077811b01e6044407c82510a1d142e000800b001200540078011065e0cc41648423002e03940198035040e03a4075803703c6080427c80e303e20db406d8367041608ec11e80f301da08dc07c8235041203fc073824f040a043c1ab8119024604b409b8141029609b4285850d085211642128233058607240e182b7036a0aa40d3819f0a1e0944088811b024a04bc09c8143029a099c137821702ba0e1c26584b9098e080c03680a308c601f405c822700be02ac05b8299098213dc1488469030e12ac0be839502e609fc10e450f8006003c08082470482083c19a820c8a1b002400a800f0022106c00b80e503c613e407181f106da036c1b382150966097c02e826700fa085c03683870971142e0048015001e001c009801105aa0f5c211801701ca00dc0f184f901c607c41b680db06ce01cc04c80b300fa027c05c805d00ce021405184b309ca12ec2148459084a0fbc1fe83d9046612fc116821b05860e5413b81c9043a070c13f82b702e60abc0be82a7030e0694148819d032d1426000800b065e0cc4103838f0722081410580e7047a03b411a45078002002c00480150006003c008832f06620b2420d801701ca081c07480eb03c613e407181f106da036c1b3834706ee082c10a823b047a03cc11b80f9041203fc127810f0232048c096813704be099c10b838707120e141c584b9098e028c05c80b28a0b002400a8003001e106c07d8243020209241068251066a0444107811b06ee049410a812f04c204e2281c009002a004416a8423002e039401b81e309f2038c0f8836d01b60d9c0af827b02d20a0410d8173043a05f40c38291032e0a641508227034e0efc15481b505620adc11681c307f60ffc0e484bb0586028c11980b908ae02d427644fb80120054003801300220b5420e801701ca078c27c80e303e20db406d8367086e10e421983e109f6089411481b5052206bc0cb81a905420a8c0d38199035a0a4c1578189045a05fc0ba816b050209ec10e821b07ee0fec25d84ed014602e405a450180120054001800f0022108c20e80e5006e13e407181f101b60d9c2148459075e08cc11282c3052207240e182b7036a0aa40d3819f03320a641498227031205fc0ba816b02c209cc1348217070e132c23184c689ff002400a82d50846107401b83fd07b208b410d82b104f60aa40b581a702ea067c0bf81990312063c1498197044a067422d81a504660a9c16182af0392070c15b44fd8022039427c80e303e2036c1b38387070a131a27dc009002a001c00983c3084600dc22e840b046608bc16182b70392070a27cc0df01b9) (ReplayFast.packedGroup 6 0x21404480b3016a0494097851702ea05fc0c4818f032e0a640ce81a5054e06cc15782b5045a070420081c7058207540ee851b0506087428e821b04fa09cc0a8826904c6085c12d83890a4207b41f8838d09e2084c10182fb09160b5c28f451d879e0fdc26f45218022039401a84f901c607c406d8367070e132c10184650a3e0bcc113451b80220b54072803509f2038c0f880db06ce058413d8273043609a410b83870712146c26384cb08c6080c11382f30a3d146e0008011058a039400684f901c607c41b680db06ce14641f8838109da12fc1f983f7094d145e000800b00220cbc16482d5040e03a40b5828102c209ec10e827304360f3c1f6815109be098c1cd813b041204c411b8127047a047407a811301f6094c28b4523800e004c1e1803703c2072c0e28291032e148c114840907aa08bc10c82b9036e146c15581a90341148e0058009002a003c003801300220b541e18423002e039401b81e309f2038c0f8836d01b60d9c28c82a1034e0aa4281822f0882117c21e8407087e08cc10c82c30392070c0de81b705620aac11681a905460664149818902fe05d40b5816104f609cc10d826907f6085c25d8387071201b404a807d013e017404384b30682130a281c03703c2072c0e282b9036e0aac0d482a303320a4c0c4817f02ea05ac281450182ae09c40a8821904c6140409d81130262049c08e45118002002c1978331040e09842888139042204bc1a6834f024a0814105811b01ce044411a810901da08f407a851701f51436000800b0006003c1978331040e053c28682610a220eac09c8211041604bc1a68125040a046c0738111046a0424076823d01ea145c07d45038a32057c281816906460bcc0b9851f02fa07740c381cd052207240cb81c305420adc0d381b505511436000800b065e0cc410380e901d6053c2888211069e082c286823b026e03cc09680f90a1e048c0838119021d146e0058009002a003c00380130022005c07281e309f2038c0f8836d01b60d9c28c83e108120f4c1088511029e09c40af84ff02d212ec0b9806d012a028c0be807d013e02e40c3805d00ca01a4044808d016602d41488197033a069415381b3056a07040e3851b03ae0774291845b0a4212cc22a83430746085c28e8269045a09cc1588161055205ac0d38175033e05fc0cc82930311148e0048015001e004416a8423006e146411984f3058610bc21681c903860adc0da82af055208b40d38401033e0664149818902fe05d40b5828104f6087410d83cf07ee137a290c0010016002400a800f00220b1c16982d501ca13e407080e303e20c4c1b680db06ce146422d84b306860e8c28e822d05620aa40d3819f03320a64149818902fe0a1c0ba816b0502058413d821d04e6086c1e783ed04d2139c10b840f0822104c26584750442089c17a830f0921147600a801101ca009c01a84f903e2036c1b385190802115c278820308f211fc23d851f05e607d4178822709c20a6c11182930515146e00480150022108c07284f903e2036c1b38519039a0b040e4823303860adc0da82af055208b40d3840108ae067c278819908ee0a4c10b818904d205fc139817502d60582288c00100160cbc198820701d203ac2888261041604e411d812f01e6049407c850f02360444128450b8002002c00480150006003c003801300220cbc19882c907820f0c211841d002e0394015820701d203ac01b81e303c2072c0e284f901c607c41b680db06ce10a42158459087610c41ba83af084a08cc117822b0416089416182b9047607240db80f303860aac07c850f056e06a408381b50342043c154819b0232069c14a8123033e062c0968199030204dc1498177028206240a5817f02ea05ac0b0850b064607e4179851b028a04ec0988127023a044c280821904da056c0b2816f02f2060c14681930a3e077416081c703820ad40d982a7034a06740cb8291030e05f40b9816902be09c428e83d30422094412981110206046c282812501ea04bc11e8139046e050c104814d04ce09bc10b815d070e09fc25c821d012a0e541f6809f010a12fa28fc0070066080427c80e105da0c4c24c82eb0939147600882d5002e0394016803303c6080427c80e101c607c4176831306da036c1b3851904520a8414e819703460a44152818702fa05cc28e84bb03f612640ee82c1038e070415a81b3055a0a9c11681a507f60a7c10d819504ee0a3c0b3818502f605c228ec0010016001c0098011065e0f5c00d801d01ca00cc10381e7040213e407181f106da036c1b3806d012a028c03e809f0172019c04280af016602dc272834d040a039c11a80ed047a03d407d85170212044408d8125025e04e40a1814d04ce09bc10b815d070e132c13f84c709ee08740f484b507fe0e5425f45018002002c1c98509042203d4129851701f5146e00580070026004416a801700360074072803303c6079c10084f901c607c41b680db06ce053c0aa815d0a36055c13882690432085c1e483cb07aa0e1c11484b90542028c06881970172036414880af016602dc06681870996131c27b817d03d212d40b9816904fe09e410e821b07ea0fec267451b800e004c00880170036007407281e303ce13e407181f106da036c1b3851902be05a41408173043a05f40c38291032e0a8411483d509fe0fb410c84bb04e6)) (q (ReplayFast.packedGroup 5 0x12e427e80a3017202ca283c0010016002400a8003001e001c009832f0662106c103850b068e0ddc1d6820b042a053c1308139025e049408d81110212040c2838211078e0f74202834d0a2a081409b80e7025a08d409180ed023208f408780f5020e040407d45078a16141c28280f48a33000400480150006003c003801300220b1c16982d507820f0c20e801701ca00dc0f181e10396071427c80e101c607c4189836d01b60d9c28c850b06ee0eb4112815f02d205cc0be818709f60a441158197033a0694153850d0432140c114840907a608bc10882b9036e13fc15584bb035201b404a80a3034201f404f80b9033601a404680b5052a13cc0c5818102ee05b40b182750a2608b415882af05520adc0d381c3033e07240cc81cd0526075c0ee818902fe0a1c0ba816b050209ec10e821b07da0f3c273841304420bbc24883270a3d144e000800b00120054001800f00220cbc19882c905aa106c072820701d213e40f880db06ce1464285834706ee082c10a840108ae144c27684f1041211dc11b8217047a09ac07a8263027604c4093811d0226094c081850504d209cc0b0827d0506086c1fb821c8a07002400a8003001e001c009801105aa0f0c211841d002e03940138035006e078c27c80e303e20db406d83670a32142c1d682250542140c0d3822f0552117c0da823303760b0c0e081c9038e070c16081bd03ba06dc15882ab045a06a41518199052606240bf828702ea05ac140827b043a086c1ff83fb07ee12ec05180d10172036405a80cd09de080c28f81f505de134c1d282208a1b002400a8003001e001c00983c3083a142c1d6822507aa101c1148503045d142e000800b00120054001800f000e004c008832f06620b541e083c30846107420d801701ca081c07480eb006e078c0f081cb038a13e407181f106da036c1b385190a16085428685110a02057c0b4817302fa061c0c684fb032a08ac2918225085e116c21e83ab085a08cc117820b05860ae411d81c901e6070c07c850f056e06d415481a7033e06640c8818b030205dc0b6851704320f241ea8229053e0a840d28197054e063c1578189045a05fc0ba816b050209ec10e821b07fe0fec1fb84bb09be025404f80888a2f004416a801701ca078c27c80e303e20db406d83670a32145c114829f054206940cb8297054e063c0d982af03120ad4116817f038205d40e3816b05020b0413d821d03ba086c1ff83fb09760254051809f0172020404280b3016a146a28bc0070026004416a80170042039401a81e309f2038407181f105da0db406d83670a320f4c27f82110976094404a80a30222027c05c811b0102) (ReplayFast.packedGroup 2 0x800b00120054001800f00220cbc19882c90836005c072820703c613e407181f106da036c1b3850b068e0ddc10582150a32055c0a88263027604c4093811d0226141c1388219071e0e4c2848205042203d40738253046a040c07e850501ee09a411f821704720e1c1c4838b0412)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x1000000000000000000002401000040022000090000010050000814402000260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002401000040022000090000010050000814402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (ReplayFast.packedGroup 2 0xc4c16580db06aa0d4c27d84890086012c0248057008e014c24f8329090913ee000800b00120054003801306620b7c1e1841b09f2038407184fb008200e41b7848689f700040048007000a0b1417082e901ca00cc10084f901c207c4176830b06260b2c06d835506a600ec01f84850652127a27cc0df01b9) (ReplayFast.packedGroup 0 0x40048007000a0b1416382e105d20394019820109f203840f882ed0616))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x22000080000010000000808402000220 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22000080000010000000808402000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xd1c28880f501e208e41048395073612fc2558085013e0242288c003001e03ec1218249041a0cd4107450d8022005c0728033006a078c10084f901c607c41b680db06ce0dfc036807300f612f426584c707f6080c23184f68a1f0004005801300220cbc19882c9078a0394006820709f2038c0f8836d01b60d9c1af8363040a039c11a820b094608fc02c823900fa08240378395097d142e005801309fe06a41e4850b043113fe0048015000e004c1e083c3084600dc27d81b7035e0aac0da822b08ba102c119822f05860adc0e481c28a17140c0d0819b0a1613fc10e45038002002c00480150006003c009832f0662106c1e280e5040e084427c81f101b60d7c10280e7046a03b428082510222046c092812f02720514130813b042a04c41ba8377024e082c08e823d022603d412980fb02060924121820f066a083227fc00b00120054001800f000e004c00883c107860f5c211841d078a005c072800d006e078c27c80e303e20db406d836706be053c138815f050205d40bf818909fa08ac27f822508b610f41d58233045e128c16180590192072403e80d9038601b406a82b709ca06d41ed82a9097a069c1c3819f042e0664134819104e6062c0b0818102ee0a0a27fc0010016003c0038013000a004416383c3078a005c072800d03c613e407080e303e20bb4185831305960db406d836706be0a54149818b033206040cf82a302ee069c1148283055210241ed841502c206d41178273056e142413481c3042e07241c381cd097a074c0368095091201f404f836f00b2021c2618341094513f60048015083a10cc27e822503320a4a285c0010016002400a800700260b1c16982d50786108c20e841b078a03940198211040213e407081f105da0c4c06d83710a020944088811b024a04bc09c850b08ba10cc218840b07c213f41198225042a08bc1148199052a0984149818b029e06240c0827102fe05dc0af817502da05a40b584ff02e609ec139817d050e086c0a88187074a098c148822104b6065c177821305420bec0d381ad03660ad40e081c70582075c0ee8491064e1272285c0010016002400a800700260014008832f05920f041eb841d08360f1400b80e5040e08440f184f903e2036c1b3835d06be081407382350a020944088811b024a04bc09c822b0a16089428183e307ca0ffc1f683eb04520a8c0cc8293031205fc0ba816b0a1e09c40a782610a1a085411c843b04121394255806700fa01aa287c00505aa00cc10084f901c20bb418984fb02be09ec0b4821b02e60e940be8287030e088414882ef032e0a840d382a9056208b419282f705ce0b9424c8497009e015c02a450b8016002400a8003001e001c009801105aa0f0c1eb842308360f1400b80e5001a084401b81e309f2038c0f8836d01b60d9c1af850104a2044408d8125025e04e422d843d07560ebc119822f094608541618059019209840e4807d01b2070c03680d5056e13940da83db079e0aa425e821b034e0e1c0cf8217033209a40c88273031609f40c0817702d9140e000800b00120054001800f0026004419783310592106c1e280e5040e084427c81f101b60d7c10280e7046a0a540c5818102ee05b427f827302a214242818395041208e42868269042e142c1a383770416085411f826301ee04ec07e81310206049c129811d02251436000800b00120054001800f00260cc420d83c5042214041288111023604940978139028a098409d821502620dd4093820b023a08fc08980f704a6040c07e450b801600540078007002600441eb83c501ca003427c80e303e20db406d835f070e141404f807f010e022c251834106d2130c220841509c91416008801b003a03940f384f903e2036c1b3837f0126026426584c708c607a425a45038026004407284f901c607c41b680db06ce0d8c2818505097e0f6c28345098016002400a800f0026004420d83c5042213e4071850104a2044408d8125025e04e42148389042a085c13482608a0f002c00480150006003c009801108360f1400b80e5001a08440f184f901c607c41b680db06ce0d7c28082510222046c092812f027201bc042807d013e016404a84a3097a0dd41c38215042e09a413045058016002400a800f000e004c00883d708360f14072821109f2038c0f8836d01b60d9c1b1850104a2044408d8125025e04e411482a303320a4c0c4817f02ea05ac2828261042a10a421d84bf09ca01bc03e80668a0b004416482d5002e006c00e80e503c6079c27c80e303e20db406d836706fe0d741b1814f04d209c410b827b070e0e2410d84bf073a021404f80910126026425584cb098e118c0f484b48a07002c00480150006003c009801108360f14072800d042213e407181f106da036c1b3835f06c614041288111023604940978139068e0ddc251821500b2098403e826900de085c1c484be8a0300040058003001e0cbc19880e5040e13e40f880db06be0814073823501da03bc07980f90202091c07d824101ea083411e833504160d1c10744ff85aa058413e816b043605d41e7817f045206241518199052513f60048015000e004c1e18423006e117420583e1046608bc11482c3054607240d481c3035e0adc0da44fb8012005400380130786108c01b81e1039607140de82b9038608bc0e4845f058608ca27cc0df01b9) (ReplayFast.packedGroup 6 0x38407181f105da0c4c06d837106be0814073823501da140c0a7815502ba059c0b8817b030a13f41ea83df080e0e44114822b045e082c11e80f509fe08740a88269028e085c09e8387026604a408f811504aa0414280851104a6044c08e8127026204ec12e82630426085417d8459075e14541198225030e0b0c147817d039206540b981c3053e05a415b81a504f20a9c10d81b3055e0ad40e081c70582077428380f7047e08e4104851307fe08b419282f7093d141e001800f01fa0914125820d066a083a289c0110592005c07281e309f2038c0f8836d01b60d9c1ae836309fe08741ca839b097e12ac042809f01211406000800b00120054001800f0026004419783310592106c1e2801701ca081c10881e309f207c406d836706fe0d741af820501ce08d427e8391041613fc10e8377042a098c09d8131024e04740898253020603f407b823f047208241c28395098e12a406180c7017513fe000800b00120054001800f000e004c0028011065e0cc416282c705920b541e083c3083a106c1e2801701ca081c10881e309f2038407181f10616036c1b3837f06ba0d7c10280e7046a03b4281814f02aa057427f81a909fa0f541ef8407072208a4115822f04160a8c11e80f50a2e06240bf817504fe0a040b9815f04f205f40ab821b030e05442848269042e0e1c28a821504c604ec0988127023a044c12981030a2203f412183ad01ee0834112823f052208e40cb829904120a841c281a7098e0aa406181b5018e0adc05d81c3095e07241dd81cd044e074416c830d0905145600480150006003c003801307820f0c211841d006e13f41ea83df080e08a4115822f08b20ebc119822505860a440e4819703860a8415b81a7036a0aa228bc00700260f0427e83d507be08a4115818f0a2e065a27ec00b0006003c003801300220b541e083c3078a005c00d801d01ca00cc00681e303ce080427c80e303e20db406d836706fe0d7c1b18503029e142c10c827102be05a40b9817d030e13f411585150a020874140817502fe06240c781970a2e08a4204822f0a26062c0c0828902ee0a0c0b0827b04e6086c13483d9042e141c1c384bd00da025405180bd01a201f404f80b9018e036402c8087015e02cc06280cd0946132c263834106d20d1c23181e9098612d420c8413097e08841cc82ef09a6133c1d484e28a2b001c009800500220b541e1801701ca078c27c80e101c607c41b680db06ce142c1f4841106f61424139816102d605d40bf8189031e065c28b8229081208bc289818b030205dc0b6827d04360f6425e84e7012a027c04645178012005400380130786108c20e803709fe06a415182a10332069c14982a9044a06d422d843d046608bc16182b70392070a280c00b00120054001800f000e004c16a83d7083a106c1e280e5001a13e407181f101b60d7c28184ff03521404251805900fe0284064807d013e02e406c806d00de01dc05680d50a2e0ddc1d68215044a145411484e50546117c0cc8293031205fc0ba816b02c209ec139821b04d2085c1c3850c8a2b002c0098011078a08441f685150a1e09cc07b815101fa098c081813b04a604c408981270239145e0058007002600441eb83c501ca13e407181f106da036c1b383630a06145c27283ed0a2a12fc139839504d2085c1c385048a2f002400a800f087a10ec2594515800e004c00882d50786005c07281e309f2038407181f106da036c1b3850b08120fb41178513031606040bb816d04fa086c1ec84bd081e139a289c009002a108c20e803709fe06a40d0819b03220a540cc8225033e116c0d3823305520b0c0da81c903860ada280c0010016002400a8003001e001c0098011065e0b2416a83c3083a106c1e2801701ca00cc01a82070422078c10084f901c2038c0f882ed06260db406d837106ce0dfc1af8363040a039c11a84ff035206840cd834106d20d1c1ba83ab042a08941488295032e062c0c0817702da058c13a815304ca1404139816104fa05ac10d817502fe0a240c482930332067c15181a704520aa420483ed07b206d411782b7038607240e681dd0a2612fc1ca8209047203c407a851104a6044c08e8127026204ec12e8263042609ac17d8217070e141425e809f0146021c05c84c30166104c265822104060bbc24e451182061442289c011002e03940f184f901c2038c0f8836d01b60d9c28580850162027c05c8095015212f420784e68a0300040058013000a004419782c9078a039401982070422080427c80e101c607c4176831306da036c1b8836706be0d8c10280e7046a13ec28082510222046c092812f0a0605441348263042e04ec12d83870262084c09382fb023a044c12981030a2203d4078823904120e5428984bf07c60ffc1f682290542069c15482b1045a0c9417b82e705ca127c24b804f00ae0152289c0070026004416483d7002e0394016803303c6080427c80e303e20db406d836706fe0d7404280b10a0e027c05c81fb0122026404d80a50956132c26184670736105c27444fd8002002c00480150006003c0098011065e0b2416a841b078a005c07282070422078c27c80e303e20db406d836706ba0d7c1b1820501ce08d421b843109fa08540c4817f02ea05ac140816104f60874139821b02a21424131813b0262049c08e811304a6040c07e80f70a1e)) (q (ReplayFast.packedGroup 4 0x145c0c4817f02ea05ac0b0815902a613fc10e8377075a0854112826509f60de41f483890a12085c0ab826b04f6098c10d813b0262049c08e811304a6040c07e80f7047e08e4104839b09561364048809f011113ee000800b000e004c008832f06620b2416a83c107860f1400b80e5004e00cc01a82070422078c10084f901c2038c0f882ed06260db406d837106ce0dfc1af820501ce08d427d850b09fa0f2c1ea83df080e0e44114822b045e082c28b818902fe05d40b5816102b2140c0ab815f04f605a410d817302fa061c14881970542069c15481b505620adc0e181c9039a076c0ee85010a26082411c823f01ee03f4081825302260474093813102760974131821304d60bec10b83870a1a12f405180d10172036405980cd0996134410181f5093914360168033040213e407082ed062607ec1fd849f064a08b2280c005002213fc10e83e307fe08b419282f705ce0b9424b45078002002c00a800f0026004419783310592005c072820703c613e40f880db06ce0d741af820501ce08d428584fd079a0e4410584ff043a141c07b823f047208241ca839b095601ac048807d013e017404484b3085e135a281c0010016002400a8003001e001c0098011065e0cc416482d507820f0c211841d08360f140728033040e084401b820109f2) (ReplayFast.packedGroup 3 0x16002400a801305aa106c1e282110a2e06240bf817502d605840ac81530a1613e4281815702be09ec0b4821b02e605f40c38515042a099409e81330252047c08a8255020a141a27cc0010016002400a800f00260044197833108360f140728207042213e407181f101b60d7c10280e7046a03b427e8391041608f407a8517031205fc0ba816b02c20564285851104a6044c08e8127026204ec2148389042a085c13582628a1700040058009002a000c0078013000a0044197833105920b5420e841b078a005c07282070422078c27c80e303e2036c1b3835d06be081407382350a1613f41e683910416)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x1000000000000000000002801000040022000090000010050000810402000260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002801000040022000090000010050000810402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1f03d5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x800000000000000000000000000000008000000000 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xbb422180db06ce0e1c1c584cb040611ac2368227045a0bcc17b849a8a1b00040058011065e0cc416282c705aa005c00e80e5040e0824074823703c613e407181f108860db406d836702c209cc0a88263027604c4093811d0226094c08180fd01ee142411c823501ce08141af8333041608f407a80fb02020924128820f0222046c092812f027209840a7826904e2085c13d83870716086c25c83d9012a028c04f80b9011a02cc27384cb098e0f4423581e90442089c16e84828a1700040058009002a001c0098011065e0cc41e083c308a6114400b80e5006600d41038209045608bc01b81e3040207840e581c5057206dc15581a909f2038407181f105da110c1b680db06ce05ac0b0827302a2098c09d8131024e0474089810b09fa0f141e9834d069e08a4102820b0546039c11a8239047e03dc07e810304960424107811102360494097813904c2053c1348271042e057c1c3838b02d212e40b980a302fa02e40c380b30522132c0cb8299040611ac23682a1044e069c17982a9036a0ac415b822d03860bdc0e4849b03ba073227ec0010016002400a800700260044197833105aa0f5c2298451002e0394103820901d208dc0f184f901c607c41b680db06ce0844129810301fa03dc2848239046a039c102835f0666082c11e80f501f60404128811102360494097813904c2053c1348271042e057c13d83870502086c25c821d00da0254222807d013e019c04684e508920f641e784e68a1300040058003001e0cc4078823f01ea082c07d83470492083a27dc0010016002400a800700260044197833105aa0f041e1846108a6114400b801f01ca00b40198207041208ac117803703c608040f081cb038a0ae40db82ab035213e407080e303e20bb41b680db06ce0f241e683d5071e0e441c98229040a082c10882a301ce066411a82930472062411f817f01ee05d407e816b0206058412981590226054c08e8265024e04f40988133027609740948263023e0544135811502ae085c12a815f04f60e1c12581690502086c1078173043a0e2c0be8445030e0a440cb82a1034e0aa40da82b1056e070c0e481cd058607540ed81dd04660c7c18e84fb097212f41b881eb03f60fec109822d062e122c19682d7093513ee00a800500220394012803509f2038c0f8844301b60d9c04a80a3013e02e404480b30996080c237846d09be08b40f982f705ca125227fc0010016002400a8003001e001c009832f07820f0c230845308a2113c2268207041208ac117803703c2072c0e282b9036e0aac0d484ff022604740938131027605140a78507040a039c11a823901e203d412184fb0a1208641ea84fd04520454151811f033204a4099813d028e05440ab815f02d205cc0be81870a1606240bf817502d605840ac815304ca085419f841f044a08cc14882c3032e072415081c3034e0adc0da82a88a17002400a800700260f041e1846108a61144227822b045e00dc0c78293032e08941508421034e08cc15482c3036a07240e182b68a13002400a800700260f041e1846108a61144227844d045608bc01b81e10396071415c81b7055606a4281818b030205dc0b6816304e209d40af815302d205cc0be81870a120854131826502a204f4139813302c204a40b5811f02ea04540bf8255031208440c783d3032e08a415082a3034e06641548293036a089415b8421038608cc16181c88a13002400a8003001e001c00983c1078611842298451089e08ac1178037067e107c112823305220b0c0cb81c903860adc0da82a9034e067c150819904520a4c1e98189042205fc12a8175022a05ac08f8161025209cc0998151028e04f2283c0010016002400a8003001e001c009800500220b1c16a83c1078611842298451089e113400b80e5045608bc01b81e309f2038407181f105da0b2c1b680db06ce140c0c5818102ee05b40b1835f069a0e3c10c827104ea057c0b4817302fa061c2828263042a0cfc180841f05fe089411982910586065c0e4819d0386069415b82a7036a06cc15482b5034e07040cf82a1038e066411482c10526111c22481d3031212240bf828705f205d4110816b050209ec10e821b074a0f6425d84e7012a027c046450580120054003801300220b541eb845308a2005c07281e309f2038c0f8836d01b60d9c281818b030205dc0b6815104d609cc10b816104fa0e1c141821b097208740368095088a01f404f8067011a139422483d9079e139a281c009002a001c00983c1078611842298451089e08ac117803703c2072c0e282b9036e0aac0d481a10336064414a8199044a067c21081a704660aa416181b50392070c15b450180120054003801307820f0c230845308a21134115822f006e07840e581c5057206dc15581a90342066c14982950332062c0cf8181034e05dc154816d036a09f415b8273038605440e482630586085420f823289ff0004005832f0662081c10480e9046e042c08284ff048a082c07b823d047e03d411c8243046a040c0738253040a0d3410844ff8002002c001800f065e081c10483470666083c102824b01ce090c11a80f501e208e227ec00100160cbc1988207041203a411b838f07220e4c102820b0422039c11e8255046a03d411c824309f700040058003001e0cc4082824b048a083c07b8347047e082a27cc0df01b9) (ReplayFast.packedGroup 5 0x81c10480e9046e03bc07984f901c6110c1b68503031606040bb816d02c613fc19c8335042a0834120810104ea054c132813d026604a408f81150a16111c22483d30422095412881050222091408d80f7024a04bc09c8261029e141c10280e7046a08e411f84fb0416044c1a08369023a049c098813b04c605441358273042e058413e83870506086c261821d07b20f3c06084e7018e02fa283c0010016000c007832f0662081c10480e9046e13fc19a820d0666141c105813b047a04c407a812704860474081811304a5142e000800b00120054001800f000e004c19783c107860f5c2298451089e11341038209045608bc01b81e10396071415c81b7055606a427f8339067a0d1419a8215044a083411482a303320a4c0c4817f02ea05ac0b0827302a2098c09d8131024e0474089810b020a091407b84fb047208d4073820506660d341c784b309ca02b405c80a689f700040058003001e0cc427f8335041a03c411f80f50416090c1a7810304a6084227fc0010016002400a8003001e001c0098005065e0f041e1846108a61144227844d040e0824115822f006e13e40708503031606040bb816d02c613fc106833706760b3c10a822509f6086413a850b063e08cc16181c903860adc0da82a9034e067c0cc8293031205fc0ba816b02c209cc0a88263027604c4093811d022613f41e9834d0452081415080e7032e08d41488239030e14240be810902e604440b4811b02be0494138812f029e098409c450b8002002c0048015000e004c008832f05aa0f041e1845308a2081c104822b045e00dc0f081cb038a0ae40db82ab0352068427c80e306da140c0c5818102ee142c0ba817f0512062414981990536067c15181a704520aa4223844907a606d41588211056e070c0e481cd03a207742868283043a141410280e7046a08e407880f501f614241298113023a049c098813b0a02086c1ec83cf0a1e139c04a809f01191426081850901fa03da287c00b0006003c008801701ca00340f184f901c607c41b680db06ce0f641e784bd09ce0e1c03b821700fa09ac02c8263094604ec1a38131041e049c124811d0226094a282c00100160044197833105aa005c0728207041203a411b81e309f2038c0f8836d01b60d9c281818b030205dc0b6835f066614141058263047a04ec07a813101f6049c080811d04a2044c088825302360924092820f025e04e4130850f097212ec1c383d9042e086c134827d04e5143e00882d509f2038c1b68503031606040bb816d012a028c04f80b9011a02cc287821704d209cc13e821b07b20f3c273450f802203940198035040213e407080e303e2)) (q (ReplayFast.packedGroup 2 0x8bc01b81e10396071415c81b7055606a427f8339067a0cd410a8225041a13e410c83d5071e0e441c98229040a082c10882a301ce066411a82930472062411f817f01ee05d4122816b020a058412a8159022a054c08f8265025204f409944f98002002c00480150006003c003801300220cbc19882d5089a) (ReplayFast.packedGroup 1 0x800b00120054001800f000e004c197833107820f0c2298451089e113410382090456)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x2000000000000000000002001001040002000090000010050000810402010260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002001001040002000090000010050000810402010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x591)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2020220 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7840e581c5057206dc15581a909f2038c0bf828903120a4c0cc82a30452111c22483d50a1e086410d827d04e514260058009002a001c009801105aa0f041e1846108a6114422780e5001a08ac117803703c2072c0e282b9036e0aac0d481a1033613e407181f106da036c1af836309fe05d40bf8189031e065c28381a7055206d415b81c303920b0c1198421044a0a54149818b033206041518177045205b4223844907aa0864251827300b209f427e807d043601dc1ec84e68a0f067c1508199045206440c5818102ee05b428344ff80220b541b2801703c613e4071844306da05ac140827b043a086c2228395073612fc2558085013e0242283c00b000e004c008800d09f2038c1b6844708920f5410c84a304e6016427d84fd00fa01dc27345038002002c00480150006003c0038013065e0f041e1846108a61144227844d003e03940068207045608bc27c80e101c607c417680db02a2051c281837106be0dfc0f583c5040a0844073823501da08f407a80fb02020944088811b024a04bc09c8507042a0cfc181841f066e0bfc1128233041a090c0818253022604740938131027609740a28213029e09a417d8155042e12340ae838709fe07540b38073058205c403e81c702f601640e0818509460ad414783d50366065411482a7034a0a7a283c00b00120054001800f000e004c002801105aa0f041e1836508a611442278017004a00b4006822b045e00dc0f181e10396071415c81b7055606a427c80e306da098c130813b029e09a40988155042e049c0ae838709fe0e1408e80730166030c089807d0172031c1298059014602ec08184a3097a12a4257824307aa07ec1ca81f3041a08a410e833b054609fc112819902e60a4c0be8189030e05fc1488175032e0a6414082a104f2069c10d82a907e60eec0da82b1045a089c15b82e705ca0c840e184950392076c0e645038002002c00480150006003c003801300220cbc16a83c107860d94230845308a2113c2268017005a00cc103822b045e00dc0f1820103c2072c0e282b9036e0aac0d481a1033613e407080e305da0db4281821704d2051409d8131024e04740898507041a0cdc19d8215044a098414a8139031604bc0c0812502ee046c088850902be142c108824f04a2043c080811901f6048c07a812d047a0964076823501ce08141c7850d02ea05fc14481890526066414d819f0546069c11482a9088e11240da82b1056e070c0e481cd058607540eb81db03ba08cc18f831d0a1e086c13d8283043a0e5428880ab0172028c25c84bb06e607ec1fe8213045a0b7c18b832d09160b5c24d4511800a00441b28017004a078c25484ab076607cc1fa8227045a0cac17b82e50929143e0008011058e0b4c1b28017005200cc01a81e3040213e407080e305da110c1b683d90976025404f808d011e139c1e8822105de0be4248849d03ee080c27a450d80120054003801300220b541eb836508a6114400b81e309f2038c1b6816b050209ec10e821b072a0e6c255806b015601f405c8067014613941ec84ba8a17002c0048015000e004c00882d507820f0c1b2845308a2005c115822f006e078c0f081cb038a0ae40db82ab035213e4071844306da0f1c1e9822905460664149818902fe05d40b5828104f6087410d8445072a0e6c25f84ab010a027c04845098002002c19782070a1208441c9834d0432081413880e704ce08d412f80ed026e08f409680f5024603ec08c8101021e041a284c00100160cbc103824f04a2043c080811901f6048c07a812d047a04dc076825f046a099c0738271040a0e3c10c450780120054001800f000e004c1e083c308c2114c228844f089a08ac117803704820404283816102d605d40bf81890a0208cc16181c903860adc0da82a9034e067c282819904220a4c128822502220cfc08d8215024a098409c812e8a03002400a800700260f041e1845308a2113c226822b045e00dc0f081cb038a0ae40db82ab0352108420f8225042a0a4c130819902720a8c0978229024a0f4c08d821102220942283c0010016002400a800700260cbc1e083c308c2114c228844d040e08ac11780370a0e069c15481b5056e070c0e482c30466107c10a850104c2084409c834d025e081409280e7023608d408880ed021208f4081824301e9141e000800b00120054001800f00220cbc16a8365089e113400b820703c613e4071836d033e0664282821104a214041298111042a040c08d833f0486049411280f5025e0a4c11e8139031203b40a1817f046a099c0ba80e702d608141c7821904e2057c13d81690502086c0b9821d02fa0e541cd818709560a44055819701720a84051822907b212ea282c0010016002400a8003001e001c009832f089e113410383d307260d341148219040a0a840738197046a03b411e80f50486040c084811102360494097813902860984133821504e20cfc0af822502d20a440b9818702f9140e0088365002e03940f184f901c607c41b680db070e0e2c27f84b9016602e405145018002002c197820704a2094c08881030236090c09280f5025e08f409c80ed04c208d413480e704e608141c7821889ff00441b284f901c6110c1c284c689fb0b540b0827d0506086c1e7821c89f70b540b0827d02d6086c0ba83d902fe08a40c482a1032e063a27cc0df01b9) (ReplayFast.packedGroup 6 0xd94230845308a2113c2268017045608bc01b81e309f2038c1b685030a0e13fc0798509020e043c08c8123025a04dc27e83c507a60e4c1a782290432082c259805d00fa01b425c8387042e09a42808233058607240e182b7036a0aa40d382a10a0a065c106818f066e062410a817f04be05d4133828102be09c2280c0010016002400a800f002600441b2844f089a005c0f184f901c60db4281850709fe03cc2848107021e0464091812d026e13f41e28393069e0864259805d00fa01b425c8387042e09a420f8501042a062412f817f04ce05d4138828102bd13f60058009002a000c00780070026004416a83c107860d94230845308a2113c00b801d01ca00d4115822f006e078c0f081cb038a0ae40db82ab035206840cd84f901c607c4221836d01b6141c27f80f30a120844128811102360494097813909fa053c1348155042e05741c384fb06be0d8c1bf835d0a1e111c22483d504321434138839502be0874140817502fe06240c78197033a069415381b3056a07040e3850b06820da42618087013e025404c84bd0996131c1ec820308d607a410d827b050605dc0c0818b03220a5414d8225044e0c1c184842105e6124c11981d90581142e0058009002a003c227844d001a140c25984a3015a02e4050450f8016002400a8003001e001c009801105aa0f041e183d706ca11842298451089e113400b801d004e00b40198035001a08ac11781e3040213e4071844306da140c114850f09660174056807d017201b4037807300ea01e405084bd0996131c25181fb040611c4236846b03d20f241e584bf09d20e541cc821d099a09fc0fa817302fa061c0c68195053e069415381b3056a07040e3850b0392070c15b81b50552069c1508197052e0a441138225060e0c24210849304660764160450b801200542308033006e080427c80e105da073416181dd04660c7c24d450f8002002c0048015001e001c009801107ae0d94229845109f2038c221836d06820da41c884e500ce01f40388073098611cc26544fb8002002c0048015001e001c009801107ae0d942298451089e113400b81e309f2038c1b68503097213ec036844900fa017403384b30722139227ec009002a000c007844d0a0613fc079814504c204ec10a8131066e0ce4093820d041e0474120811304a6092227dc00b00120054007801106ca113c226801703c613e4071844306da140c25c806d012a01f404f805d010e12cc1a08369098513fe000800b065e0cc410380e901d603bc11d80ed041608d419980e70409142607c8003001e140c08082470482083c19a820c8a1b002c007801106ca005c00d801d001a078c0f384f901c6110c1b68503097e01bc04280b100fa027c05c80590122024c05284a3095212ac1a0836903d20ee42618387096d141e000800b00120054003801300220b541e083c306ca11842298451089e005c072822b045e00dc0f181e10396071415c81b7055606a40d0819b09f2038c0f8844306da036c0ab815f0a0e14341b1835d0a1213fc1c88175043205fc139818902c2063c0cb84fb034e0aa40da82b70386072416182330842089414a8293031606640c082a302ee08a40b68283088e09f410e821b072a0e6c25f84ab010a027c04844fb80220d9427c80e308860db40cf82a1033208a40c884470892062c0c0817702da0a0c27d84fd043a139c1ca80a9097e02e4058450d80120054003801300220f041e1836508a6114400b822b045e078c27c80e306da14340ba817f0a1e06240e4818f0386065c15b81b50552069c0cf82a1033208a40c8844708920f540c58219030209cc0bb816d09f613f427384bb011a027c04a450d8016004c00882d506ca039427c80e303e2110c1b680db02d60a04286816104f608741b08273043611141ca839b043212fc1e483cd01a6136406c80ce8a0f00040058009002a003c003801300220f041e1836508a61144227844d002e08ac117803703c607840e581c5057206dc15581a909f2038c1b68503078a0f4c1c9834f0452086425982a304e601740cc816100fa06440b5806d031605d425d81810a1e05dc0e4816d038613ec15b81a7036a0aa2281c0010016002400a8003001e001c009832f06620f041e1845308a20394103822b045e03a407584f903e2036c1ad8347041608ec07980f901fe140c0ab815f0a0e0f141e383d309fe08a40ba817f0a1e06240e4818f0386065c15b82a1036a0aa40d3450780120054003801300220f041e1836508a6114400b822b045e078c27c80e306da1424286817502fe06240c781970a0e0864139850f0392070c15b81b50552069c0cf82a1033208a40c884470892062c0c0817702da13f427d84e70976023404f80948a1f002400a800700260f041e1846108a61144227822b045e00dc0f081cb038a0ae40db82ab035206840cd81cd0586075c0ee8233063e1084112829503160604287817702d9141e000800b00120054003801307820f0c230845308a2113c115822f006e07840e581c5057206dc15581a907aa0e3c11485070546069c0cc82a9052606d411282b70842070c11982c3039114360058013000a004416a8365002e078c0b5850d050213fc13d83c9079a08741f3835104360e6c25584d90122027c044450f80120054003801300220b541e083c308a61144115822f006e)) (q (ReplayFast.packedGroup 1 0x113c22684f901c6110c1b6850309fa0f1c1a784b300ba01f40378507043a11141ca84be8a0f00040058009002a000c00780070026004419883c10786) (ReplayFast.packedGroup 0 0x40058009002a003c009801106ca)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x2000000000000000000002001002040012000090000010050000810402010260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002001002040012000090000010050000810402010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x591)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x2020220 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4844b0029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b38 : plus l z d 38 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  by_cases h_126 : (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1)
  ·
    have b126 : plus l z d 126 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 61 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_126)
    by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
    ·
      have b62 : plus l z d 62 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_62)
      exact peel_all [125,253] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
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
          exact peel_all [5,9,17,25] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
        ·
          have b8 : plus l z d 8 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 7 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
          exact peel_all [5,6,9,16,25,34,40,47,64,66,76,100,103,121,124,138,145,156,169,253] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b17,b20,b23,b32,b33,b38,b50,b51,b60,b62,b69,b72,b78,b84,b126]) rfl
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
          exact peel_all [5,9,17,25] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
        ·
          have b8 : plus l z d 8 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 7 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
          exact peel_all [5,6,9,16,25,34,40,47,64,66,76,100,103,121,138,144,156,169,253] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b17,b20,b23,b32,b33,b38,b50,b51,b60,b69,b72,b78,b84,b126]) rfl
  ·
    have b126 : plus l z d 126 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 61 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_126) (eq.mp a))
    by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
    ·
      have b62 : plus l z d 62 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_62)
      by_cases h_83 : (∃ i,(z i).2.val=18 ∧ (z i).1≠(z 0).1)
      ·
        have b83 : plus l z d 83 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 83 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 18 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_83)
        by_cases h_19 : (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1)
        ·
          have b19 : plus l z d 19 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 19 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 18 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_19)
          exact peel_all [39,167] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b19,b83]) rfl
        ·
          have b19 : plus l z d 19 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 19 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 18 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_19) (eq.mp a))
          exact peel_all [5,6,9,25,34,40,47,64,66,76,100,103,121,125,138,156,167,169,252] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b32,b33,b38,b50,b51,b60,b62,b69,b78,b83,b84,b126]) rfl
      ·
        have b83 : plus l z d 83 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 83 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 18 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_83) (eq.mp a))
        by_cases h_19 : (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1)
        ·
          have b19 : plus l z d 19 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 19 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 18 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_19)
          exact peel_all [5,9,25,34,39,47,76,103,121,125] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b17,b19,b23,b38,b51,b60,b62]) rfl
        ·
          have b19 : plus l z d 19 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 19 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 18 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_19) (eq.mp a))
          exact peel_all [5,6,9,25,34,38,40,47,64,66,76,100,103,121,125,138,156,166,169,252] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b19,b20,b23,b32,b33,b38,b50,b51,b60,b62,b69,b78,b83,b84,b126]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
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
          exact peel_all [31,159] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b15,b79]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
          exact peel_all [5,6,9,25,34,40,47,64,66,76,100,103,121,124,138,156,159,169,252] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b23,b32,b33,b38,b50,b51,b60,b62,b69,b78,b79,b84,b126]) rfl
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
          exact peel_all [5,6,9,25,31,34,40,47,64,66,76,100,103,121,124,138,156,158,169,252] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b17,b20,b23,b32,b33,b38,b50,b51,b60,b62,b69,b78,b79,b84,b126]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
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
              exact peel_all [5,6,9,16,25,30,34,40,47,64,66,76,100,103,121,124,138,145,156,158,169,252] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b17,b20,b23,b32,b33,b38,b50,b51,b60,b62,b69,b72,b78,b79,b84,b126]) rfl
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
              exact peel_all [5,6,9,16,25,30,34,40,64,66,76,100,103,121,124,138,144,156,158,169,252] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b17,b20,b32,b33,b38,b50,b51,b60,b62,b69,b72,b78,b79,b84,b126]) rfl
