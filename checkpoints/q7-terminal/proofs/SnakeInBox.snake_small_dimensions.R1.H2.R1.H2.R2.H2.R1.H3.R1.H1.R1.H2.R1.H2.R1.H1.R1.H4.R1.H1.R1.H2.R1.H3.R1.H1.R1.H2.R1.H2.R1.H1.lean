import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 49393565744)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 39729766433)) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 51157071) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 23 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 442166977231)) (.fork (leaf 1030024147065341137164166103072) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 70927023824959) (leaf 52615184480))) (.fork (.fork (leaf 131407143526599) (leaf 42548682827)) (.fork (leaf 68727329300533) (leaf 397467017943))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC false 9 18 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)))) (.fork (.fork (.fork (leaf 86322065858587) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 49616787) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 125908377247941)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 4292977) (leaf 57236277)) (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 56318661)) (.fork (leaf 44532435656713) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4260183))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 415991325449) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (.fork (leaf 55794309) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (.fork (leaf 4489677) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 106113677893777))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4538825))))) :=
  ⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1247920940039696207939779362936)) (.fork (leaf 4440491) (leaf 139105066770555))) (.fork (.fork (leaf 124807926014083) (leaf 57731273482311)) (.fork (leaf 50198970428) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99516876496949) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 673)) (.fork (leaf 4506029) (leaf 4424189)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53420589164)) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 48682785)) (.fork (leaf 4506097) (leaf 470893077275))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (missingC h 53 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC false 10 1 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 107213323526147))) (.fork (.fork (leaf 4292893) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 4374829))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 114912723574861) (leaf 57285435))) (.fork (.fork (leaf 4407727) (leaf 851768032564776548909739212824)) (.fork (leaf 141304224686273) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 56367819) (leaf 54352341)) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 476933612333) (leaf 50976825)) (.fork (leaf 128108608430249) (leaf 106115288719541))))) :=
  ⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 9 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC false 22 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 4440523) (leaf 112707257344075)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 4374827))) (.fork (.fork (leaf 137996964618299) (leaf 49993665)) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))))) :=
  ⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(monoC false 17 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083)))) (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 109411004637315)) (.fork (leaf 52617515) (leaf 112706183635021))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,⟨(endC h 20 false (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 85216110829595))) (.fork (.fork (leaf 15940131898786537499) (leaf 18143082831881)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 44964896879) (leaf 846815668756404478286534066198)) (.fork (leaf 4440533) (leaf 69827243728991))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 53565813) (leaf 4227361))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 4424177) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535)) (.fork (leaf 130307497500845) (leaf 120407060602907))) (.fork (.fork (leaf 56548065) (leaf 4489697)) (.fork (leaf 54663675) (leaf 1252872095844639916863203786938))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 412769706753) (.fork (leaf 62129856913511) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 623)) (.fork (leaf 92918464454791) (leaf 1064685864255900868649226977326)))) (.fork (.fork (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841)) (.fork (leaf 16516610251866202171) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 100617059377319))))) :=
  ⟨⟨⟨(incC false 19 39 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 4334095) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 575)))) (.fork (.fork (.fork (leaf 4530727) (leaf 52254933)) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 990414902064898750246514917392) (leaf 4292907))))) :=
  ⟨⟨⟨(monoC true 30 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC false 29 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 4276565))) (.fork (.fork (leaf 140204578660475) (leaf 4522451)) (.fork (leaf 688339998553290462583100424198) (leaf 117111747322053)))) (.fork (.fork (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 139103322218653))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 4407767))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 58022805)))) (.fork (.fork (.fork (leaf 4235779) (leaf 4489725)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 69827109511271)) (.fork (leaf 52232104501263) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 408071512821))) (.fork (.fork (leaf 58384693) (leaf 52212482138)) (.fork (leaf 56630687948871) (leaf 631))))) :=
  ⟨⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC false 16 33 4 (by decide +kernel))⟩⟩,⟨⟨(endC h 25 true (by decide)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)) (.fork (leaf 4227417) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 76425118900227) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)) (.fork (leaf 132505178595533) (leaf 100617059360903))))) :=
  ⟨⟨⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 140204578824383) (leaf 132506789388457))) (.fork (.fork (leaf 655) (leaf 67623924883483)) (.fork (leaf 112711552868493) (leaf 53959077)))) (.fork (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 52615425) (leaf 4538827)) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))))) :=
  ⟨⟨⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 31 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48856629288) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177)))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 138003407855771))))) :=
  ⟨⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411))) (.fork (.fork (leaf 70926889525345) (leaf 419078710031)) (.fork (leaf 16079778123998781467) (leaf 871577492225609516479488393248)))) (.fork (.fork (.fork (leaf 665) (leaf 141302345244833)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 69827243729007)) (.fork (leaf 414380516099) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC false 23 46 9 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨(incC false 20 40 7 (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 713101822022495500225963294736))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 16516663028425121947)) (.fork (leaf 132507057627309) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 4424161)) (.fork (leaf 54532587) (leaf 4227449))))) :=
  ⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 51138609226)) (.fork (leaf 55401045) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 767577834835439090877182820374) (leaf 139103053652125))) (.fork (.fork (leaf 114912724033613) (leaf 1064700371365736244199323451438)) (.fork (leaf 141304358772929) (leaf 68726792233005))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 44533509398537) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 787387293610801321311109234718) (leaf 54303183)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 4301323) (leaf 141304358985975))) (.fork (.fork (leaf 54494462076) (leaf 668530540958600925356459376646)) (.fork (leaf 645) (leaf 53778831))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 66528440279095) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 68725718556749)) (.fork (leaf 569) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 4489643) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 139103322218701))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 56171187) (leaf 138001394393243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 49239909))) (.fork (.fork (leaf 58006419) (leaf 4440573)) (.fork (leaf 69827243532351) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 439079592649) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 48699171) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(monoC false 13 2 (by decide))⟩⟩,⟨⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 10 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 4325661) (leaf 136904835801289))) (.fork (.fork (leaf 133605897429091) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 110512261111943))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 141304224555201) (leaf 123709622509769))) (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 445254361817) (leaf 114912858317001))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 4407799)) (.fork (leaf 58383297) (leaf 70927023743073))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214231765019) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 4210959) (leaf 101717107974313)) (.fork (leaf 653) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 4596271) (leaf 52435179)) (.fork (leaf 4571547) (leaf 56892171))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC false 30 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 48588161060)) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4325755) (leaf 411158897403))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 452368769771))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(incC false 18 36 5 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 599) (.fork (leaf 123709890928845) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)) (.fork (leaf 4456943) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 15935627749403353115) (leaf 132506789159081)) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 53331750412365) (leaf 473980461859))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 414514750211))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 4456945)))) (.fork (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680))) (.fork (.fork (leaf 136903762026697) (leaf 51894441)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(monoC false 27 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 58384669) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 51541311568))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 24740957888517) (leaf 110510650499207))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 4391281) (leaf 48317141))) (.fork (.fork (leaf 57269049) (leaf 851768033450220264447797690392)) (.fork (leaf 141304224751809) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 16512106102483017787) (leaf 56351433)) (.fork (leaf 4211007) (leaf 54335955))) (.fork (.fork (leaf 49436541) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))))) :=
  ⟨⟨⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(incC false 8 17 1 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(monoC false 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 440690401997) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 400554402529) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 114912858317003)) (.fork (leaf 132507191861423) (leaf 4489627))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC false 11 23 3 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 55024167))) (.fork (.fork (leaf 4309291) (leaf 137997233119291)) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 50735906884)) (.fork (leaf 452771472107) (leaf 69825498701855))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53002939) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 141304358969537)) (.fork (leaf 62129722466349) (leaf 460288582399)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 55777923))))) :=
  ⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 43085619283) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (.fork (leaf 52074687) (leaf 4473289)) (.fork (leaf 16223910910703919227) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 58384695) (leaf 103915459813421))))) :=
  ⟨⟨⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC false 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))) (.fork (.fork (leaf 42414448713) (leaf 110512261177481)) (.fork (leaf 130305886822477) (leaf 66528306044981)))) (.fork (.fork (.fork (leaf 48502539) (leaf 4260185)) (.fork (leaf 141303956119745) (leaf 80823165411331))) (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 56498907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC false 9 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 62128917192721) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 85216110813211) (leaf 16084264681195659291)) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 44025258081) (leaf 112711552966797))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 442032743119) (.fork (leaf 49076049) (leaf 4260175))) (.fork (.fork (leaf 4440565) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461)))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 121506840682651)) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))))) :=
  ⟨⟨⟨(incC true 7 14 4 (by decide +kernel)),⟨(monoC false 12 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)) (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4456929))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (.fork (leaf 4260119) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 53188935) (leaf 53328528777233))) (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 851768033450251791294456725528) (leaf 141304224751857))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51517563) (.fork (leaf 120406925860891) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 122609976631495))) (.fork (.fork (leaf 416125559561) (leaf 54628696190)) (.fork (leaf 132506789404873) (leaf 55810695))))) :=
  ⟨⟨⟨(monoC false 25 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 21 43 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43354087511) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 4538829) (leaf 400420168417)) (.fork (leaf 139104933028021) (leaf 123708011454621)))) (.fork (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 51132995575837) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407707) (leaf 47782756376))))) :=
  ⟨⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 4243755) (leaf 4211027))) (.fork (.fork (leaf 58384719) (leaf 4506027)) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 124808731320451)) (.fork (leaf 65428391780451) (leaf 50467438656))) (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 123709890863261))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 112706183602245) (leaf 467671458581)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 136905775325399)) (.fork (leaf 51337317) (leaf 62129722662957))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 96216999387271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54155709) (.fork (leaf 727958915513773156287776047110) (leaf 49256295))) (.fork (.fork (leaf 475188568873) (leaf 4571565)) (.fork (leaf 846815668756404478836625522758) (leaf 4465183)))) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (leaf 132504104607917))))) :=
  ⟨⟨⟨(monoC true 8 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide)) (by decide +kernel)),(monoC false 13 3 (by decide))⟩⟩,⟨⟨(incC true 29 59 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 4391293)))) (.fork (.fork (.fork (leaf 52078248024) (leaf 42280214599)) (.fork (leaf 4260151) (leaf 67627683438643))) (.fork (.fork (leaf 53332555735117) (leaf 70926620958809)) (.fork (leaf 16223858129850556443) (leaf 138004750229731))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 43 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 127004935774343))) (.fork (.fork (leaf 478275953455) (leaf 7147429601283)) (.fork (leaf 135804653068487) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 55974555) (leaf 4260111)) (.fork (leaf 43891023967) (leaf 67623924949019))) (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 49059663) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC false 12 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 78624276406403) (leaf 4506059)) (.fork (leaf 88521223397525) (leaf 466060649233)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 48722395174) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 409682322167) (leaf 1049828770395719859609753681960))))) :=
  ⟨⟨⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(incC false 17 34 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (.fork (leaf 411293131515) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 4588003) (leaf 55237185)) (.fork (leaf 4276489) (leaf 134702859460661))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429))))) :=
  ⟨⟨⟨(endC h 55 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 18 36 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 70926621089889) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 44531361898505)) (.fork (leaf 45099130993) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 4489633)) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 55630449)) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 438945358537) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 107212249784323) (leaf 4243741)) (.fork (leaf 4211019) (leaf 127008827564131))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 123709085556937) (leaf 4440571))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 5 11 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 412903940865) (leaf 114912724066501))) (.fork (.fork (leaf 4260199) (leaf 51675545682)) (.fork (leaf 4555237) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902)) (.fork (leaf 67627817787491) (leaf 141304224686305))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 140200686117047) (leaf 445120127705))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),⟨(incC false 19 39 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 404984128237) (.fork (leaf 53331750395921) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 70927023808609) (leaf 50960439)))) (.fork (.fork (.fork (leaf 649) (leaf 827006209981051255601953849414)) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 112706183602251) (leaf 4522395))))) :=
  ⟨⟨⟨(incC false 14 29 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 58384737) (leaf 97318390292525)) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 50870140998) (leaf 117110136348821))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 69825364418639)) (.fork (leaf 121510330736797) (leaf 4260209))) (.fork (.fork (leaf 112707257475149) (leaf 1064700371882249584611597336622)) (.fork (leaf 141304358904033) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 26940249612297) (leaf 106115557138605)) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 4260135) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4506057)) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (.fork (leaf 47380054034) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (.fork (leaf 52480950366) (leaf 633)) (.fork (leaf 437468783299) (leaf 112713163448397)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 141303419248833) (leaf 99517815234611))) (.fork (.fork (leaf 89619258433539) (leaf 423642669853)) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 46 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 56515293) (leaf 4260113))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 657)) (.fork (leaf 53975463) (leaf 1030033818471898054197563752480))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 4227381) (leaf 138003542139035))) (.fork (.fork (leaf 109410601984131) (leaf 112705378295877)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 49393565744)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 39729766433)) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 51157071) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 442166977231)) (.fork (leaf 1030024147065341137164166103072) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 70927023824959) (leaf 52615184480))) (.fork (.fork (leaf 131407143526599) (leaf 42548682827)) (.fork (leaf 68727329300533) (leaf 397467017943)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)))) (.fork (.fork (.fork (leaf 86322065858587) (leaf 1188499817268455153417691201632)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 49616787) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 125908377247941)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 4292977) (leaf 57236277)) (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 56318661)) (.fork (leaf 44532435656713) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4260183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 415991325449) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (.fork (leaf 55794309) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (.fork (leaf 4489677) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 106113677893777))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4538825))))) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1247920940039696207939779362936)) (.fork (leaf 4440491) (leaf 139105066770555))) (.fork (.fork (leaf 124807926014083) (leaf 57731273482311)) (.fork (leaf 50198970428) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 673)) (.fork (leaf 4506029) (leaf 4424189)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53420589164)) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 48682785)) (.fork (leaf 4506097) (leaf 470893077275))))) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 107213323526147))) (.fork (.fork (leaf 4292893) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 4374829))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)) (.fork (leaf 4588005) (leaf 55450203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 114912723574861) (leaf 57285435))) (.fork (.fork (leaf 4407727) (leaf 851768032564776548909739212824)) (.fork (leaf 141304224686273) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 56367819) (leaf 54352341)) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 476933612333) (leaf 50976825)) (.fork (leaf 128108608430249) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 4440523) (leaf 112707257344075)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 4374827))) (.fork (.fork (leaf 137996964618299) (leaf 49993665)) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)))))) (.fork (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083)))) (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 109411004637315)) (.fork (leaf 52617515) (leaf 112706183635021))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 1020129090227928585098253926428)) (.fork (leaf 57056031) (leaf 85216110829595))) (.fork (.fork (leaf 15940131898786537499) (leaf 18143082831881)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 44964896879) (leaf 846815668756404478286534066198)) (.fork (leaf 4440533) (leaf 69827243728991))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 53565813) (leaf 4227361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 4424177) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 69826438291535)) (.fork (leaf 130307497500845) (leaf 120407060602907))) (.fork (.fork (leaf 56548065) (leaf 4489697)) (.fork (leaf 54663675) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 412769706753) (.fork (leaf 62129856913511) (leaf 51407077454))) (.fork (.fork (leaf 4473317) (leaf 623)) (.fork (leaf 92918464454791) (leaf 1064685864255900868649226977326)))) (.fork (.fork (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841)) (.fork (leaf 16516610251866202171) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 4334095) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 575)))) (.fork (.fork (.fork (leaf 4530727) (leaf 52254933)) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 990414902064898750246514917392) (leaf 4292907))))) (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 4276565))) (.fork (.fork (leaf 140204578660475) (leaf 4522451)) (.fork (leaf 688339998553290462583100424198) (leaf 117111747322053)))) (.fork (.fork (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 139103322218653))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 4407767))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85218258542619) (.fork (leaf 68727060930605) (leaf 56187573))) (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 58022805)))) (.fork (.fork (.fork (leaf 4235779) (leaf 4489725)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 69827109511271)) (.fork (leaf 52232104501263) (leaf 4588017))))) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 408071512821))) (.fork (.fork (leaf 58384693) (leaf 52212482138)) (.fork (leaf 56630687948871) (leaf 631)))))) (.fork (.fork (.fork (.fork (leaf 437334549187) (.fork (leaf 121509793800269) (leaf 68727597867061))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)) (.fork (leaf 4227417) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 76425118900227) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)) (.fork (leaf 132505178595533) (leaf 100617059360903))))) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 11545476112387)) (.fork (leaf 140204578824383) (leaf 132506789388457))) (.fork (.fork (leaf 655) (leaf 67623924883483)) (.fork (leaf 112711552868493) (leaf 53959077)))) (.fork (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 52615425) (leaf 4538827)) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48856629288) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177)))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411))) (.fork (.fork (leaf 70926889525345) (leaf 419078710031)) (.fork (leaf 16079778123998781467) (leaf 871577492225609516479488393248)))) (.fork (.fork (.fork (leaf 665) (leaf 141302345244833)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 69827243729007)) (.fork (leaf 414380516099) (leaf 52883652708)))))) (.fork (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 713101822022495500225963294736))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 16516663028425121947)) (.fork (leaf 132507057627309) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 4424161)) (.fork (leaf 54532587) (leaf 4227449))))) (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 4227373) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 51138609226)) (.fork (leaf 55401045) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 4522421) (leaf 615)) (.fork (leaf 767577834835439090877182820374) (leaf 139103053652125))) (.fork (.fork (leaf 114912724033613) (leaf 1064700371365736244199323451438)) (.fork (leaf 141304358772929) (leaf 68726792233005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 44533509398537) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 787387293610801321311109234718) (leaf 54303183)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 4301323) (leaf 141304358985975))) (.fork (.fork (leaf 54494462076) (leaf 668530540958600925356459376646)) (.fork (leaf 645) (leaf 53778831))))) (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 66528440279095) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 68725718556749)) (.fork (leaf 569) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 4489643) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 139103322218701))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 56171187) (leaf 138001394393243))))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 49239909))) (.fork (.fork (leaf 58006419) (leaf 4440573)) (.fork (leaf 69827243532351) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 439079592649) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 48699171) (leaf 4530727)) (.fork (leaf 106114751766673) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 4325661) (leaf 136904835801289))) (.fork (.fork (leaf 133605897429091) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 110512261111943))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 141304224555201) (leaf 123709622509769))) (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 445254361817) (leaf 114912858317001))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 4407799)) (.fork (leaf 58383297) (leaf 70927023743073)))))) (.fork (.fork (.fork (.fork (leaf 85214231765019) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 4210959) (leaf 101717107974313)) (.fork (leaf 653) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 4596271) (leaf 52435179)) (.fork (leaf 4571547) (leaf 56892171))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 48588161060)) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4325755) (leaf 411158897403))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 452368769771)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (.fork (leaf 123709890928845) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)) (.fork (leaf 4456943) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 15935627749403353115) (leaf 132506789159081)) (.fork (leaf 56138415) (leaf 26939175854089))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 53331750412365) (leaf 473980461859))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 414514750211))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 4456945)))) (.fork (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 1267728283084220674327277207680))) (.fork (.fork (leaf 136903762026697) (leaf 51894441)) (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 58384669) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 51541311568))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 24740957888517) (leaf 110510650499207))))) (.fork (.fork (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 4391281) (leaf 48317141))) (.fork (.fork (leaf 57269049) (leaf 851768033450220264447797690392)) (.fork (leaf 141304224751809) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 16512106102483017787) (leaf 56351433)) (.fork (leaf 4211007) (leaf 54335955))) (.fork (.fork (leaf 49436541) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 55827081))) (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 440690401997) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 400554402529) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 114912858317003)) (.fork (leaf 132507191861423) (leaf 4489627))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 55024167))) (.fork (.fork (leaf 4309291) (leaf 137997233119291)) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 50735906884)) (.fork (leaf 452771472107) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 53002939) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 141304358969537)) (.fork (leaf 62129722466349) (leaf 460288582399)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 55777923))))) (.fork (.fork (.fork (.fork (leaf 43085619283) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (.fork (leaf 52074687) (leaf 4473289)) (.fork (leaf 16223910910703919227) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 58384695) (leaf 103915459813421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))) (.fork (.fork (leaf 42414448713) (leaf 110512261177481)) (.fork (leaf 130305886822477) (leaf 66528306044981)))) (.fork (.fork (.fork (leaf 48502539) (leaf 4260185)) (.fork (leaf 141303956119745) (leaf 80823165411331))) (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 56498907))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 62128917192721) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 85216110813211) (leaf 16084264681195659291)) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 44025258081) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 442032743119) (.fork (leaf 49076049) (leaf 4260175))) (.fork (.fork (leaf 4440565) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461)))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 121506840682651)) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800)) (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4456929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))) (.fork (.fork (leaf 4260119) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)) (.fork (leaf 53188935) (leaf 53328528777233))) (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 851768033450251791294456725528) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 51517563) (.fork (leaf 120406925860891) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 122609976631495))) (.fork (.fork (leaf 416125559561) (leaf 54628696190)) (.fork (leaf 132506789404873) (leaf 55810695)))))) (.fork (.fork (.fork (.fork (leaf 43354087511) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 4538829) (leaf 400420168417)) (.fork (leaf 139104933028021) (leaf 123708011454621)))) (.fork (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 51132995575837) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407707) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 4243755) (leaf 4211027))) (.fork (.fork (leaf 58384719) (leaf 4506027)) (.fork (leaf 4243797) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 124808731320451)) (.fork (leaf 65428391780451) (leaf 50467438656))) (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 123709890863261))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 112706183602245) (leaf 467671458581)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 136905775325399)) (.fork (leaf 51337317) (leaf 62129722662957))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 54155709) (.fork (leaf 727958915513773156287776047110) (leaf 49256295))) (.fork (.fork (leaf 475188568873) (leaf 4571565)) (.fork (leaf 846815668756404478836625522758) (leaf 4465183)))) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 1138976170883411369896697168012) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 4391293)))) (.fork (.fork (.fork (leaf 52078248024) (leaf 42280214599)) (.fork (leaf 4260151) (leaf 67627683438643))) (.fork (.fork (leaf 53332555735117) (leaf 70926620958809)) (.fork (leaf 16223858129850556443) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 127004935774343))) (.fork (.fork (leaf 478275953455) (leaf 7147429601283)) (.fork (leaf 135804653068487) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 55974555) (leaf 4260111)) (.fork (leaf 43891023967) (leaf 67623924949019))) (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 49059663) (leaf 1238016210762704572061983604852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 78624276406403) (leaf 4506059)) (.fork (leaf 88521223397525) (leaf 466060649233)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 48722395174) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 409682322167) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (.fork (leaf 411293131515) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 4588003) (leaf 55237185)) (.fork (leaf 4276489) (leaf 134702859460661))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 70926621089889) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 44531361898505)) (.fork (leaf 45099130993) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 4489633)) (.fork (leaf 57990033) (leaf 4489645))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 55630449)) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 438945358537) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 107212249784323) (leaf 4243741)) (.fork (leaf 4211019) (leaf 127008827564131))) (.fork (.fork (leaf 4538849) (leaf 447939044063)) (.fork (leaf 123709085556937) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 412903940865) (leaf 114912724066501))) (.fork (.fork (leaf 4260199) (leaf 51675545682)) (.fork (leaf 4555237) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 767577834835439091427274276902)) (.fork (leaf 67627817787491) (leaf 141304224686305))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 140200686117047) (leaf 445120127705))))) (.fork (.fork (.fork (leaf 404984128237) (.fork (leaf 53331750395921) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 70927023808609) (leaf 50960439)))) (.fork (.fork (.fork (leaf 649) (leaf 827006209981051255601953849414)) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 4407755)) (.fork (leaf 112706183602251) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 58384737) (leaf 97318390292525)) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 50870140998) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 69825364418639)) (.fork (leaf 121510330736797) (leaf 4260209))) (.fork (.fork (leaf 112707257475149) (leaf 1064700371882249584611597336622)) (.fork (leaf 141304358904033) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 26940249612297) (leaf 106115557138605)) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 4260135) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 643) (leaf 53762445))) (.fork (.fork (leaf 4440525) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4506057)) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (.fork (leaf 47380054034) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (.fork (leaf 52480950366) (leaf 633)) (.fork (leaf 437468783299) (leaf 112713163448397)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 141303419248833) (leaf 99517815234611))) (.fork (.fork (leaf 89619258433539) (leaf 423642669853)) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 56515293) (leaf 4260113))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 657)) (.fork (leaf 53975463) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 4227381) (leaf 138003542139035))) (.fork (.fork (leaf 109410601984131) (leaf 112705378295877)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [969675685138790386955816965,984185451737702101558333453,120139825651574157971471,984185451792022408108281873,120139825651606370488339,868114404279976009485094934,868114404802397964306583575,15575365796859929,198069007849241469819353306711420375066,127596536662731886633,3961659608259595000986059673643,127596536630518583346,116292382422731106390067,8451416384296620163979120694,8448998237509485726276882489,2520761214370643857659362973193361171407852240965710,8451416384296690532723298384,4586521565243456971681755232042199650415,126803903128046243961,122368679916897112186,3347527697054273456135469600892,36775956605,38386765950,38923702399,40534511744,43219193985,44830003330,49125494915,51273240708,52884050053,53420986502,53957922951,54494859400,55568732297,56105668746,56642605195,57179541644,57716478093,58253414542,59327287439,59864223888,60401160337,62548906130,64159715475,64696651924,66307461269,66844397718,68992143511,170744811672,7906480082940103114029633689,7933077041267435314578821274,7959673704446862335775183003,1895449268380,1901354979485,1907260625054,69233787912823995730329813979313,127989809984170758323,70363060031578063471875343061181,567325449858684569211668351634444489,15624128417435851,15575371702440140,1038482444534174224814287,69692032375755693610264563912926,8451416384314775299976958180,38072566459522385006671518982285820258488577,7986183889217800907299852549,65443329056519850101964758159625,1761687081226,120541450508,34482631860758726583260007265997069,1439801270833192475938840372119165069064391943890276630,170726461719,150605435160,123761889562,148996395291,162674381084,2346908579241555807318237291782612121459058992539537697,146312433954,147384996131,129132171557,133426352422,114098213159,121467850038112489768,20182276857107519421843902088233317956446199151989985586,4375833734931270198132414435167456825653,118260847290719539511,103009051139467647226168,121467608145554379070,66777441649381184134555636699468,1546346762942753171240079804751058510713166,281815159004974887521045105129060307280,64908623165520406446452809338982737,121107518086383866194,121503834853592469843,48992479713681746457435693675903551480812719674075379575884544119417633337642946983,4794534399378897559488234187405583248392240329017962488322931439707487276421733716319770730170310437819692252959007006562130760131,27292613355959259328964146486591402314804886517091438684051849417281529946590219176599080833535]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5044618272506232736376693714843223922027136973246692334824111218734007459291652813179803133983980982976598071945750180494471824984722670546543509190238038507570103124088447418893970491880086839651865759046329164464882081989041455933804029324483268520744675474990726006770753667715433583048748793783807954805306824059772446234644236491533654499182534413643787563262760276265581558335536063735174427906702651441624832917625118369396317330872539204567243327871717201718635392375383703636924081578520155443560985331316106383487052536609442339780208504300807463379361904545947971529792215372689157753951885789385736110559693886041934284826306857416861897978287722826912086820200496018399563004894870669658120195581112330320641313577688838439667598163808352773981950478994852562094711960698337639804830262027112438540315096435771111905779471211355526610509527479884516606647573322125467988282523552879692016091831904830685052556563765141481172412384838637641512748556570263506447370924809962276251072845222650682712833461937341063160423076849303305725828603926141528017717783462550430521031599956858585646676998764028067945025760564103909584989692415681547175169100245037553262990202915875071617928957264994808892096747448523495570765804061477858331168509135989882199716469264825387998409961176296771004287560003589062124947510473461153366523760047413139738416348104057413993039641526256240507116163235241183928564012570932578532408406091339414625526769077129483162469660420008462088066108151191912066512431737572424077838938417638551307378922096541516179497923667559404091744699786967644295729239863827370961491597403346352497341320307886549192853999689033534686560502717515647673044306314602600796438562743454402879530471482069074642115800307575790587097774148621286095049418608118738280765675309378143062804430550745214440575741153262236639525905818296713917843630702100648543629566335507941002394457104123756168631838775204866913909601818888108558659705890879757969896431643447113602395260316063427697674129224435911763159144052825447279856478125958269081483889734590038409661198334049058244643217507147848026784524700682990594577843183060044673638412641770096220502386941730107785899210283461164174825571737303758010060290883632485219615880180259115038981215807289264513864587389027306406613803706628241664191255136208828278696926228507693251452192415979968407826834950334522599038346241242573742459324168422117541023835636481064627068282480213946257416877537737958841751160233068227939219806098778637626525237375288129044890943735804851223724324499855101508101150432295732965639455030605309687607564894038153050887939754278133486454595854586552079541013456490036549143172766757995549020135844267034172314189427533907951025737995688511485556755109155467497729878420150067428012668752593038080078546999173547333109945691435236833367796634844923111188969015243583505013189180027804508639022656448195053130310596385695584823703352796059202720328248334810860792651733527886677008886661374351481100858228414629846764846908748774966589399378141472731643073980657902840853692618)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26933814522102169849422687204337403626645050233565702861386054266547743625960411413358032622174,244597424051107799771622916636940866156,4586566354429101257452281882572462297727,252573684006177816238196290913606439552,8153984033592630577723019907,38067121897598018521906339983573242393498268,281815158975264327168581929053797487328,148461097697,150606222052,27720473643054864648716862831619770066178425761426335217545376825335714559,967166779398174318821544709,1840079803142,117178096354247612404498,974875963039274552627987,981369216953220314796821,991109097824138958050072,7356828727185507732824659269435200897831558848760349332250,15620745081886997126304986552984532618027852827221196935966,3644632100508856551023087981343,569112520318955044825235587989607202,89162127092199144606650601701643293897115918668581,2480200526620553762751782293983265205493992259687210,69491552580311540810335514628909,15324652449207086,1797660382001,1803565962034,300707184788970749413139638476753866997675168570,15320253865825083,37808897559263344393583656522289998,307710043474977827085676354779142863931187204951,20180117565863490147530074216412300148917059584344036192,1031704150026294503215971,69236481321630906087779769586534,145237709671,1798198039401,2464124278962933761566925659050183055811429022143347,1804105061236,14832005203465077,14831999297885046,547203061275896808048828805144220551,4482687477912054575820421199357784462216,20186103900565604804019857744794954319528926172766376841,1798735696778,311057201673539447808240220712296158092,4165452681614586865748271833765122397689442652088571917872656157243701356293195759126332462436531412175786949,126769088193474859978,125107202749927265227,8395786021504639781212656599,133427401688,1846523040729,1852427899867,68798059615363393466925545296872,121503641340619854825,1834710438890,15126698479162349,306806014093868873628156406454910215135405183984,146314007537,168668389900967863533668204095521408405135891104058608096252,1359487314007093691645873956024467485020762875317133803786441727]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1184428818465281449681098927756823305558440815331960586198984934660747374630222598014292713971439771757528424648467884854289407909465878629904678718186470795622394956628314024317840429674493313506015938248873973993437912416907539873466486083981535799759528286320239259368331457667376448093923315248613214979738924385869911919812092389485406278223978131721145902627286226284211531747283738517469969031673793333608751324183804507391310217953909915052057825258703162766150479895030592853902588627236085994650906948874830424193768064789797882208152275664774891033330230501683223550909773328711015271548179542279400854459275539804412779489843799219730478634212096338043073541816612431101058375812858527226235674893603960993926556916768575523732610449667093811460974579074142483104505455483984614731661502030157275171410339892016856318313855092299040427300167144803733854161497632871478805318895832350827936133167453321031613262737862517206002207366829437439139031708348415397008503180580216140644830034488873135754139907473824853680954830615284318652468303152557200807567402786577651087217626440264523261855203884328196248922325471775273896904032579597351112881349892695292855508340960144491449957759253970741524870197797536491301842867085130170119527784767897951715521353490861942291035273321129343513568871654491164800740039266976235505215415991265391375438225493428027061307555303557793507321956255670247365505710242791184505465661010614836691294533874859784854172153445156068132858445403737170001411928764123306897036273813816626630542304171288441124887614469397313265298956360494398802618664847434804288917097179902349136869398626333914438944082011542216990459589845451110157906050746201103477074165556242571239147864857824670761015329860319899427928558767105969565942577773573324054864072607229383214357363224048300145883485930978814258537738507639260570597433646541958759987554037023706917361181933973509559490975146866192136767634424636968242082925094314684442024542841144881475676520804034012115283830463696699781421840032313940043139981575732902624560564615388029215145073226224004717200125858613800905733300274176145321569547627984557240156738461329987224713248745962544636093827088265836772793237327256123363047514808403145368029495068071374714291047815782019568619645033480150385269493932904126078555786826783219582842201655991312698109532169768917305503947730337620359842602454475006349980695553820559988086387149897780107416842762378454952602543265876934407507469533385606807432891691807420889693936370467389399100152291456682250860268131136314580834685455300621505045109983222099765731165816210503729865990091198080427720466505173746072310669928577933568759701281303332334281949695527926487095962982020366077666898406936814202332682255897164044481468581516320191131246715814590842999831562714120640892537138569760029077129695024652329733393920528386116976364587274184166372)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15478992077165572,8454055301716740797470184454,8427458933685218955626648583,8400862565653697113783112712,8374266197622175271939576841,14585690438865956,1394988688891961232895452241493293304710395929669258392423273526,15223485031093303,14634074856264780,14682453367886925,303082239347012352869539428751481508948,93319656712455823315624723941771631972243397047388091435952973798872158,1786386158703,11395169483040472800710267119447732876933762206100482259792516093073,221991379978436481854760193775177634968,124566241661439956209635158663428407103975857926761349853710873015121841895829602720582001588919321897551434933,3421001371233980951501569065901379944624677319636461307957335349042877640740041032443008203,69236478903779410971505909142733,134473048839004391865198345694923741438059707110608,765278710653010493284777990344165467152106001565818843387211545175509311578608961194549777465361133056937141952127852967870798484786242690061817,2212981581445182859616453031909602832874902365050367]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3606749607059125414486255674223443621947861873861862177248987968756620058808445925293229346238047193479276976368529980935986699990333849793860206348219579954491851993665881325120446403547278064641102810606306888044003105495864837610237063106488920078574609789129667572557021222749196397790770914632268062992876775792724305800977228737143860749225127556587995467758090837320456321970820935935533487778114380933640502079270318237819002531865629288824715989005769492041500267321717981331559541008335399562927555115257656080029608587137763023472607788400956090241631117920936711054622511107829874660550451381131371971671944596686445884355755553018568423853981561973482189233826731825831670664346120304024131551684561984490344059538703026163672761729158733233667692293313709535071743400163926634397691527267108672011994987064882568004968556594640718124599845391457637263034798949324111681575640976032047326290689220512053326812992300476794171273884386244197443177554166021896231614687593872299334880263189428320189967910476494095787978552893552963799650377128476110207363530038910574864524138739408932358363607048553240398549630424136668026268594670252367288309803791961478826216181545075626077022628374456087186053732425120321279749201974587118813483132855280849016110199020294167901859337107817929263719210195545468140774626161729325881876410109391316870740734776400107357776355519219845160748544633389626565701222895155033757189136420483125617311955116558578922520955658709872944319037765755068461254238388528386722349815817213021009632049694934346692412579932802449510983972559493592361123896539799291206223865336060857665476287470074386906993049985353974569684292464049430616468073108392939311411898922428190966289862084344554877285958164803584792967214254810264408176418178621126488290597192536551766592319558207859816292862734258910347497341115175841295654738943743150029801494368862222857719736414053170501696218859146708225253605391995083102852984203955222199532107477846774854970447643498298741654183786329071455832736905524362775113660030057532498256843013550017037230614930469488276552276921270375745741398810868829021871096173741924898210342344125671403660375338877117705359894466256890770456753370420181584657570780069695979935914790055297815090978653259859274588154082325593582940011313849473375049931119417892043780074959622379814176063902227620309958849268388412436907115593385131615732840441939540325206844397943214917939695543483845734160659341093583031777894874763336750613086548649295185951288130620046814106593670362462183681622255773266269877020326085658685612581765772086720457193433531332848350027580854727789058753969511152459587282420492909132634998559636861894691285020020312131273817788861157299936500576023774718885501291285604090332707819112)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [145776743949,337644682622688423273093138116352284177,121467801659600868882,1101603216089123978159704847960623535298879574400046616,6201541421942310892659774295551564263579650528751103935551003476530715,15474204284393287,15421421283809096,170286705184449180133475359371689817685614332944972961716058,2538200396985001069073362815663837763388163762689895,15623744308811626,125940452402005907308,148459788141,14880365998348166,15255528269179729263531745190806503339837822884,2480201953536128884511444819305891365056553316095911,721436678945659073170893001800667029246266930610050986,126212673692029695732266477506987117447250238323258524855098083119120869602571348952070634128043163321810393005,6269163197669461961000410529292735192807450739508375493351255936222466074117145906232231609471858687960398678264185625791568837333977305653633456090,511106002535019581637652585949316475838116036202828983385317610497055654603803261480940160502333453898616754533800643290357405678,11567740760946491629888384122511449639402400670966283992562747678492106380355465192416741859869260295017158721593770001427722898410998609014393262808565389311]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 13112620349454988525517792516873041415465598882227182728670667360464795029301553425671639526354147591206587301610848521800227759852052879534307915365585560411603898250892871683071488820693142621499984106368350899501595160098679011401919803177082348909819098506364154621917073343956703869973103195673226664972943629632448102682214366881789942387060484015725461078937382143937643226527216023880348971806216565646340025852199088649983813343744101294837764829752553503676555830516210517106376300577066918050861846287959576958350899323866451113723576994602375552911355845328126387169646063941825658200015141179253156936162262174281311149728369612412043352564822946558703575472503504899884467279452072138633267298494854119700555474286963280433595905177406443953505597453680420098811973339978113572551647211956477789628258476306966577923106558034705512186828318247844764405323938668319495712722532881526724380887582076657939655829856421582278268417161791563462345314821940131085077777665921341546104473507376477404241344481233438772429393519952575505095455652902614137063960189168716331078054046292223297317851169663702838873148912207262458078328838651072820184649859223224297617010201926840551859453150879280101491885685404051436387787541314355049705980876216580215137670550328288744177470558511097502284421213360330593518949684017728753105076295122968368340439725598439986237650356314099210525651917066926621636723419578965560358735749293496796208530031464269263799398882290153590209616919944510226906777872726599829467792817962075216949406358089132134151570519385347667169889282538210177876936551768373145946529147447956604534769819925538954600952939823153435397551398322262857926482928739096144298321456853386769531094902193237644495811607806827672620295515903077962737315530150251823523179726846489465485309705103056455341499374791205826995072829158187786034373798509083133712422722498291388807782282067256011825784660395326763786311069042322412658595006736171111368644317876010972102296690163715054173992500963495492911785421927146328918187776778741762727285652661212084153054618723346104570374380432107814761458724961431736374857787509044427758351800243768260111349769920813616621481538946520259171393178837022778124968974081554480127767761304429171512319300694014511949877957397578197488018185177531436254956048582634574069160582930233735536068765429562624896594554365177220999310090712635617571595911057706755504529955250392539009095228974938799601018840087290410014194713613907331527456676432786552418633003377798972599647889447793044089919499529940223135112193017928473047890084575300967628092913846509909531438774097920129430516802701192558615982841565058961410375986151243352233241413736938858589514968105843094596443339702293495178345275480036691243146427938503090722601582285530659223430229812188344158530964872)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15131114779875383,69235813989854400959545846601801,567185007398778506051506683612305482,166466546995959875562675801277010031415166316223573380438123,119089606531404503148,119882240065821710446,123954140504610445446,64907355517322089671424339678337159,11403541418213943771050471567801327439871739167124678960189066971145259278119135599659080490874229597143527319219019596737209633643534510,126764729727234611398,15814508742990576089702503368545095176169033852481508224869387524552617347297779185873837351972279821015250,38682501290526603175637321275183071092644056,4721985020816235739213540194724495857902,52651709655859661535861547018764686289157081633504101269262959313568465937229322479,428653131237932566656495670479476170859287839435550735888416784944377252468712137824524,12652896838872818508923730854799186934931511072077224745234,221997789259465972898250749747359193364,88066000847858773580431274631656733483131696584981,3268289863133344097525284804886,730416145139295392617681729139864373028979547398478103,70581075013579181215741166590234,70581075010332554258768285505819,57003381317803621266705598980817587093056845650371,463984755115129876621854791727922221865464417510365638,1051739546661867618933194,69471743203144583336206282103243,69235813989854400959546115037650,147386046931,93417811359010069981052000774434095988345658346173096606496670655024912864727113214714406954297072642381139029969209978124277869389839178206,4615343940339763719919879952863,93643213932323565718236500442988372860725562643815940669538375489460717,730416145139295392617681768759990259259221490043984366,431324819895818340390211533451013802132794214692631532403185257334359712695057461287423]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 262416515477951218927788570034969228114572908927427241561948518005811324374626066157031071834801213789276884863610195443630100543302197936075541186745865320869976016708091489644371899072557082712749608318118972967514425038762909950562008763604309215070095288752094657362816271312545260630585989327500766419996245287381403318892144800686662554900056248421630016452936798990976871414419126465247293042644007648668403503423343110794130920569571143025543271711628249349424291244240281090301515360995521055915944097640497596132927025483236581076375697142503740917914456293153955657659895715953081046671738979494464957514364452213608733663820533587716947932014806597818868742452650155647737285501979112351446499371573167280386605469810388253285407796861033817080764292814114451251880480247619976580377670477580229260583376815785075983066063754492179721421592885879985322830916399734596214922496063533399395312306908030951211652252310877368083950350069951547786826144713582411180664864045137683298680955244794045046761900707016678717326717769151916566756801020962941037168804615129652561924637185141778346792145988102574720001253181918419207967601026785843544190805995512107127201204262909474364545831733779561145939955194292484341274448390282299066179736231850240624778699245998953504263141633812368631087231622623338261237560846884262186922404156676813637916279334733680956080806793988444527297634919866265078725670434633372825672723947764936351710766980634186725384541738181025214124615552081624745478973929826330639223443861444938820324079704605281291821931535379061138335220342589959407153741425839142405473782445350239567061392072606887442817463851366668888459090502509516240062075506084307393606642765257698764456084655085247049886298929513573975138728483455392062943048245511946188846847531744721676775281752973484780657647086363567848426981482041353229206250424946675574871767764038022757786792661304566442270169628344216425181462720612381853574911116927929793423969468997459693984259513837077111889257881309958434780517249462408165712509960761919512925555685472501579268289638533268074869094294136367439022829586826600031765982599664601806729273473876836350461508483675359895005844369774064789321507039295283658385203418903591429439493468557207054648046876436911962751612046266478218290148650781013145744638282915652066058799591283985928503738436495806084277757252138402312267734738324380448966552016241834132049360461007825029001431687744115137743480126515571080486373646113523513595760390902046165959161103747152680179450691886309821735285808287819437042712634229246051956260481152606095052217318305130310876492767584391062626400327388869437078903866660054500023966554944487370944373991862865293839277408675801781317170952931592719001083390392703375180700512277476654421181040219382200225735954138272)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [431322805978448249369472326853974703291100584640081780239904905768402855280349580368395,587086180760775114447575832849596537248542082326317159831948813016576778879502318524198563901355638546427106230926846684404349,122688936619,225985959985051634747715398348646783661,3307929333751311697785712351991,1051739511868956834994937,1020436963898601742741586810895632476440327043476007972167075477952238815662967918302875654014808280298791488297787,8395782774877682808331574094,133428321103,174754145169503078390636245998650291141387260460169928514392,1392033864528069307989559517553872978499968160049399287132454464251130282973527294880258848967329740591588628072877820203031184120669,995358587674393336159071,2394658755651790345576782378744409626555558394831838048,52766394429644534351408356638519605591472922585630634281612305083033815089998870201734413375533360294706863793686705652888119486686350300928986609420828878356216348131040191,14779222202489792,20721142113849150405355639811693163683980075632821378005,126332331384838101974,771982828204774335315712197768847058171284217396999227941774045547431893976,110980242577878604061657,767123998817822217544860867095224558678735536621445232879378990096474971099,15406820717451808012813410808477985348600520178668149734310971638392721841882771046524213821177308124552168,15175076990786537,15570967213480939,576414167304315092601760240004045811,432261955963104941824337872924811999348922634008972375033459213209174316661679870471583340975271916004677774752620241096514673756186544437425640693667388094507396242568732843002,37647479032781418922704661857418014485429235636594617830653233782266315794971161856216097828146971306197621719358422775648382246624255]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 368449532595784647360260992064721742863205016894203283843953009031599707887624751846473280860594234385595295595596212530317436288095036596551971150715853946908757366359379304147882487910322221873902056004299185068755201206522199464686144921294317048759124459149845531092898609962278793267501424643203863031057449449030942778375783797779924616640563617974559888003651226412104875083394225761789296430119493397358013760582508677535570933575350771825281500699345255318478418384032473387109256259651537159425121583874355202540900701777549084730377901095194981780611025744036154558825724319696928650319880382508027165506493124987003563031297351904866825769852934530995693060624488007641517166951418106939945762309175635640303530766480208932646605257485233228335135046897290728818188376597399826957974564740576633906420014271726988698238258009709120398953218551296854036188524786434752010310915187194164028638593360141503219449216985894280253110619714379967018480134241795490866874115257320363945331419760829125502097508835744374519950726801897107531244811480686057956553387455027262556241338772698158429575128842930383063557495470558349051908128718356595497861415540170826899186167185918353266790327593752922283244595334131707485921178110607592570377962429733592280157653791637325427621964324198189772945009732996193728908454022917364739268378307668558844160670855164380861311402897034541815963020290421665657684928992035117143055546968970217931564523674075815646531508683811498389015342869404306728439786961203336373884972705663283457712212913571182740989017862257308215964941161092938775245234751415872068148510474999587074063541117546355198118724014591504635392601117065227827105609266030496809598509098657086492079007591407539184646665960511389937141702535622679051396697314536102489935608327581045111397484155259349647731060636709029465805055847930555079490988339845385365901109637377579126371374367508632069235977968829536823188152965600823784979149591645066872762724755764388574240664626725652919792760626100703861280336121880976279948910447755643784360993490058347655225766437386906448848552988318114555270110435709947471677432988359420271556259411760753415555339823773020189293791452284301907283781699382792996916425696311829672777304614511327791187337526108621211675118177595216893899031301343049935195505134950835666544872756661950113311998702748293354854485637442912128312292749996961988450588539734111441748425684324797872901767288557449459440386305054668272895009474763475813265586351387697393798570519686016550438259634938700812191963261913798168354768702325132093397881973219765140160179756895367573877840609786943697060209489313138309747494390386624227052862705908803982320767786932233130494965374201563908761151057108598273713441651638921037677013979967936078528461859196424)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5070913132336882697309108837758,2089611449497446662377196015217191286538031713236393513847615708568972,1041998045708973755407758,8536047980341835442569944463,2332290466231174073518897502125044249186313200802354823436788448730529,308408148236545135807847315886641081787489865857147657371051264843238532532933982657527276131421874943635978497675428008372311260674498044,8318415064341359094017957375]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 848549897425840647421444680360228729159653724487676701697705723342628445051211579694700102963972497218441748900900074555740809065897346981885954119020713514414577831813898304984790693029837673946985688507386294536689592920487384984312770975418739500464793019075810039830988169473238298486715633424894242817701993013770780140153675144687562701948366753779989206071843584681457943968569184869734310959533205907253098807448705542238992736163354810471129937948585289359098626603187154140155616207289674854085521512347429006190732110985385869088007834405564352370614783915665555092683141376462428392485113351231868317258702124387324627888132798488938635256114439686274449076688357793119028111721481652165826562417389117010908877409088931029122983337820271920559534577660765157802844418830190614375703583192449500080749895754980505288006107656812165535902955549206246102004453590214789907829641580496779998074796937613845376979198263254805789203920331399686536681723070861499204876470336692742129187099618718563390897101633141837782985323752490614969559587397330431316289586806742273419894888185683153876290377123178400900958335300005522398029069941149632745016617521741473301281308507790548776633433099670240986330045244540064773671182554809103053323227620132536857883316142673141718612925682581689975184107998310722957373269992018142170022084026001561985800159529982975875981417770694506082269325346091220031789162676328338768867494524400663651446789966864148221251277983055754413372690335630137606876814865994203616982703297132057808714709074288824567206826041911657288141989775681160795901920795683173464329340300777526793193948218956255888601058284466185424759944390073817057067738754722975541250102286091822512641021373277340183405810417312052165359731994951479354996618171273206616292042692082421906237700404137773641323149478159816316204786325265191409827630005427763626148859817588174285191458710770404927123253154704302248675137549747431866826580320942440802618036587013167564103415050856601000043656532661092490972253024371865997892082929156769155781762103141474444432026237183648676382174703089820951738458736741916228415763105856026502122118847639390923762032928770790561376600675644301423214306875435478665477981576698685732264394284315825080383064442158754938513962733385738875424463801861844298590665642937307605866751886248664253128655302817112913851201867800926122288378719896328177638556303036233786075025291069529024919311728079660376005213671234684604236588084460781789134526473527582933240269353942041319976042380675097642223638906517900262783354051888694385774591628417190938865641025103103889296330850179932384714702512464205242188810146740312562134823031523438496356717089380886998270311412351919896)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8318411817714402121136872960,1856164024318063256859687639693604316276100036954613137727518650046725473646899900521322246576862764582,300707250082643500774894189197454587492435074783,148458741472,531721056566413536629612374869054856937,122296565148254543595,69451935860136988395560926027516,127161046494980153086,1051739115552189626392321,8615850366254026133736365826,93546855033423903343151988560913966361182278524681,4497507343157222096874899679046906486538,36843570185934074384623439707704358464462603,68800709502841121739191320944396,68364942519754471736135082155789,8015285767888661174575800078,126372767029025152783,68582827220223616352292376256272,8068479389395420396321349393,8148270264377416997968912146,305740289611161949215212099532488089365,38682441475266792854423040603865357403103007,4692738435204877347167925724912043532069,1051738754028333201694511,128386126751916302130,8451413137669663191098040126,1886803859477779753957546047814508133087817173535595293130336897094506109910747273530206885528701673301,38944454999495923014058473184829275,8533630128432108728648572768,1041729071504341245632355,121503834854666346341,93546141322454630607574079636474319924341539610471,126764681347112181608,123918058929422540657,4971874301383395579727426822002,124314230557874659187,567164722963112728963099269512896377,8451413137669733559842217851,244591987909763624186192053007472303996,121936281575574478717,150607011710,2603972876948478525307845899362831593364893601701780,3367337155829698736964179206037,563610084124321720607035296874340247,90989004122520579011160741663113041916900956970904,4736601158942535139664857735437189193630,4736606528769869814110629977566932475814,303082807363423605350829432214898614184,20742921002627451836902776790808498174328712378284908478328851679343276958210783953040170267854080398372670077346590339735467,69235813985132034476676201389997,20402610097,1870148247476,69235813985132070505473220353974,69907439983678096490954147078072,2763679236808994183066645681352103928875077497896180279010023385964498,70581075010332608579074835455958,2480175326430026290113971556328473490097493665488859,578199019349431717268613525490966494,225985960004830868458990729612585738207,119244221520597432836064,94238906646489766739832562870248995735542195632012762634374335882207210,572682221933314116438563186411675630,336315535746646865059021285535991570416,15623750214066164,119244221546996451287035,69699524089060115894348656484348,4646337068680388796477049560847623495679]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 96301661343577198614694550762990870519476971465711410208035055554221712658582287923879924990449137047489223592973685500157833011346257938694761108357289759632159773604953831219229450233768669998511855575817703981142984665785126907990697702776338330502437424225187930023659206637908748324745222913763344606331559241608756220038509777286959064415774982378273093047314079501999248916563666555198337790593461844055515715221260695754214228930814411663174360343162926649558736597819910951519727981284472605275919324726136901754669358447748807342261310753771215936775088023272811196586495392070954811857827624304685356178154522734441619808859523059074676853663884522200262103771595623988634247976026926809707889351589644440894956050908000216991219108023962048888460026078204342894780602766041089085090717437361251985183551869470103048879543581937812599268328317800406662411667364287700653779369241739031396735025908388466480493818633466384518157577594593896224415517621443225387642558872908794197289337832821490263292522891715052235211438286800266438743705073380574400300063790185715738505605567496889234006099620896090495132955597550980510089250067989790070600232992314198120753459434022782033346473711902783480537149692529758525030578136833009042587183615694317378898041266425985866946091359838722253578838371361027704544804145366340173736904188957342539982922644795305501565154807868607825977715024117976152106951056408021923219218917605897417169148931490227915786737802634321132097451035221228110122638626484509139634488225488845661429397782284503910581464818747950991769855470586875401473764538409578435785134485323610339090020645740804626377248274996347300437529886700407343588095932683711363173311289741399434624803836335303680333184386303763875451092888852553076702366596318629356643616009327294724650919317196963430632344427563469430168546108470793089233223026818700359847751593766515421675667274322799531684124416126488067492374611558659626189495576770335012189744425430314005839792935447238650373173678746664322236025863014977673984753277985477268517998173625515514311612144967769990479001896704129310458453140624332197982172534946761661967739981311629620886524008754753276473323815617819258205597105184381430127863645421881989531037231689254499345181105540359643563693026814602198433354676029085524962989302419281559243912661109940643030649781741388422741488165192369613715981600064959577690995958110080351685216430018129223614182316285274868069958830404252954411873721696750128174653398381443334860325280073904493321781519557311282756395524843800302833206353693806452716246639942817286614034620111482731960880558776065293807309966805203079598183753056543682234892239693317735157796145714629041413521290199572616683574872985209473307948689847064090545051744842829131453781526247606056334694631496435551762644136870870774273884337937617076343733813612182749985998159969525686694732370054245148760215730048193417820996416497362816409194458513274560421630281482989156531009226625776391869502871211510229592017801288306477731260141493)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [567179788214567956376512165334589440,120674974606304747522,20323791239514023076874387739659640644195295636461035538,1031694024650072796766231,170730659864,757350523475337746682750522219097884104106336487219238,567164952748396619660350758539337767,4692738435204877347167925724912848838711,303082563865569638664074849975632404537,578199039156478248738720929056661565,536111811079938383627946955227897919,133427142720,14730843690868807,8451416384584991277619191891,563610084124326442973518166519554133,308812961593071462686982163617972390732914303065,118358399674219322515547,2571448578001354796699263485477284406331048516984938,69235815202176403069772645081196,69235818830280045900932190642287,19616700277626383640804422088134825411881966800747126595699,36854108303537377390137123866494485926060158,297765327136073585753056527721607209116,8451416384440876089543336093,14590089022251191,8209604950552738325084610745,169926008853524085898974540871294013258134488523807395846825229834932092827386176439951849589182359770586124571307932945991442892,86585643527157940291963720074697771754458039614232351335989523061987123677,1050768589480844292329851279282707470847905323732196462562809101215658948670186443474286794168201602978081170104823,91605865667002652217383172975306206955721805949489856105423354,10622636995438159480446534044050543900424806854673458300159952466223614,118657260815488328191]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 51717344396805247217642827648589370266745978634894478450953983351700401024652964071679432835671368015342152296834867706399584225832876384934508729587418058003751097088655406064540762738043457756667672322992967698559274725173628917276697263224335787920718628971847665712586999179207262839413381419292005707929842382108476084715151920237951144764957474679192453407196105107916399774983629496470399766162318074759222045746062311892526887139816231215256885072475969041778411274782199522366879612634644172402482686262082726253797809886657397855998486946649208645775877069399141877106929179944964736860123112262502423193419857662478969031484519491075425455776904528641582768203424713053637858166843038189981665041657342499668400363753939377066052812220602674323183653547492976652306829754471176353270102586006511443329259888089968996869915171365794840799116621335736260230180112662672223154007866535042704328254715673540893490802132410929023466419561754361767078621990508533020704564792058851797249909713140222204269068031148314380735507969247853005401829717185794722193675149392060778524451125333393124910051161421355229963184201041391304897519672431624303976565608891295700901936556532072952437442079188164640886104653467837569472757549047944080162434202237682136105013811751183192446179706672093978879165061701508399244508960663922821048272350523039115360662237880704430302799650481901870158326812298325089975495951725598240088207151452115022961984396654119521278521741318848287434992931692389004491903425616420760968414730999743194605521174325586837109879899218050899620173157743256803818318197690618270161917465092449452745061475973748145931549928465472328659566879268422051528287119724167765065778221300122889663346979911947201894719612449363848010798574182604711502293494389278667833249904911797702561355650136027274704371895420399284950513413256430850629476348881185206028250497957180727898641780633301734924531175179923156333475778972872541377618929757420953912526148819505867903974730630980822061633933060966627981025728254387088058506416492023342736491659101072534309951317898477682682025183474646695015754983001738505351581182524813888360192210477443974943888433937083904779737314579683057541697120267757046888708606482849945897850244217312783293629675195642622124289391376902327042616132851463079240107492126692430817079243770590944343361841487682096810763867599734524568421394677032281160840972715493825612234991414944508644629495377198692587122311555071798753627483506106518709586956255336787590022180379294131897603067656626120135533092302504255426551915331300045744523788571390893224829845674008126435777789312205618379089189922450719316715884929573959679442141512121788317578024396632820562587440609837035117528946914552930039012492076151737477806433206775729030631839705840724233230368776652966124290666384976214913976740)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [43893531317140859200334999466353175,11322435208096395816019826375613662111549895790381852145043510469149,303082401606292808860307489078749962800,53232415392031486192946044991145038396420740248207766327513485169904591493,412155165214900215492961422828289472015685898516705934523107718675103993782532487357087,20251953296303995262581394572033753464669156782855266998,1359085579496023463668855926600745161967366821233848010890388156,169926008853524085898974540871294013258134488523814821919504607701337739650736169947081717213068463156435876736187655168085566417,10622636995438159480446534044050543900424806854673458300166549535990738,297767761025218769955777777254577218517,563610084134002571896918069562418135,287940310008455020510356893803585870308888227881947,70525944061802529718680239925638942255489568452522299074197026475637130451277166874193167530917489195881388469976245052398,281815078043705989663732045959830709234,1359072191477290389341806241355010789523380151561023672056652791,165364562954303390436955633973446652993570611986417873691642,38528052839460333633889094190185135953495706366440901517873870580465243092680132742826658836686440716968600417739976586425434957259775]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11890168617680045176992027426541539983087165669462256937194474034573738923117682543234536072054106431808060367371903766177179096506973977727086953655189548022693895191641810608119163638089549650903865707828119984713977265948869539905609247416364187552320570617983392899382997565301265015204242205703769630563107905030486342036793083799562115416187253602001358658639512129146430219875759445321319136153635642802722426229977095761051128910610221081960096408479424045713398861548416196475974740358159741643635908552861679215339020412318193112085526978124675746708485797377743285488079561748875378730466068171887341290939198733700973803126036089693128524918255830229806848380455556652527680354942806840243205321949976633316587837328807646800361607831293569534897251559238193944430423342717807902346401961610810136235935230304244166683282673597772839220262473950043336581688306342466443103551244793754055526378320827457302810246952715296994273429303789281513620072540050246078407449531779518971005897527991856347016973446548539655789054058954133157816420828341410433570463196747593798052783408804448315611838956600183239993154897419478397473009351418388955531198632197923498777003756638980418622838277396410839325170708819880545911438130265452762487877953348847554870652658624134678863940625103619472368777570286052045977421209738192846055761964332113736235483551773264100429161180860584861496203626089720279843639708472711179114191274093900487444625464718657403699259009230038019698770243799035549082001780781835803431676964007192377323781284984061588257481181149641371644740047969788967858205997398035087795694233013459312086855059307039665777301861108219857712048120684955796852842633559573921367114855675524687873237274273300860369285714845696808318088838866806930914546607619283486944976563678743482940502925649864913200299178884096495029832918649370172121475755529798179932838699554866910058842621387789431707081976989156482673832244828926408943593491261157535455401382935707153684413836070910180369902472957816492169922216631090528118300561668385822867670581284164761179134834653373749533439997163863125806631545304628187238411144869739841350338960612549091192823356673283611565929550224293488942009746943507369381613513663677880688992257875750879964897205153138376790401639960863270862880697039434620044971049236894048461537642533682101317219640451461891641581665105312628049402487599488399858330554360305774204911784934307491957286702244115255904260789318522883683011267128811946957788236316218832101251605502583805323995601783934237378099163989096301189747040914336757229386220549755959906169194139678588457197323733432467621248194859531817728174134541363938075541077063947725555071498530420147222450263459876728257087194220365475207894040842836113609835730890755017789)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15623756119843990,121900248380509004953,169926008984658890326619308946433639919483313433439932815108162045209017349953553492922587867491653854108665886767835606885180835,312544660957662650649536396401522173445214668363699605395667289425498972475732223539859215594130533026784173979727045242061546912529622506,6524146836602954846330791193151885443953175063796259726112789456651473409758454144194259741921415625568051407980274900013065886943343671771991816571591104027051191019007]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 703414984271649488689785653669208699319685268195385282397178005716415043404254404006178454866140533803212379455501456360517976614946162964270385777075808991744192003210372219367826247522897245888726330227555432848917991068322408430236311158329245557468736514728625313610861810838532956352529372403621375384878433310590292792125249398778471659344339941117111501040532255121914386987343161840759490038101751838243885163594929456558509108948223558580290595954466563577303480908550791484459050246578885993047303123396763132234480583564184563870274412940833292505742474787842336738453337481804072065781485943847116009228323408538928070403585464692456616040701214404603903132884816550409973458377722886978205934621020303440319447713749244928234267021118741188871051171587357019037632983897786340959368351292467549370232580503713169229005813918456309825764408441225537031014776565282258162559330385400160038723618578621326642476599545781813495826085456169548591628947563460890790306377953706320920988271459409658126619988093699710052787166236815249107598412645522817127439916778877210392620087797339091857131620642730810140055260649172266584649672398534614612698910414898962869822478559371239915369077482586676913609025461456580229605284840093194859814804814235876090131399400784598393316873884424583847306748973153318542203181878942701904703248711309194222372124714430732668193381634826421129552030770856501336446243291893380159584974678268808024626894441284627455650310020701061241626328326611417301906480018221941050496419096038962869758612728484622748674868596057650913446929233546745873880616585305260435972585675763403096352574714357972605232238569317818548473101327479666427894032664877419440153626397874403968137297599212465071977558563467236702667439443366401384287019489853949901449129334855041768289372200295773190679275950409629525003218874927550956907600111732086359407882296967612122521021879001790911520080285938343287719927501460234599621441936144685849687968949478642931015249269647190377877236744496141068665701836329780617501649973583957240381424568649421798163019286133851560791651410070536636770473049555261869414542248892968851912239876569158088941243626890302454255194055279595649412734736794872661586229543110199876847451349054556684461459142759397960551539230297667114712096302855225371992405379613957262673041159864574888382642148548765715814273696819660949901674454284174914890213144004792034880839463424001062147684576671564803481605895410889895470004988716987942760365198087628635431651784736669567617916415128301141731989542474604947285497672991930937557639493946125283837163004135266679803696725019402581418835190666440542451729209313120787320804333608389028664046719138131331192435886911388069292026203198230380)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20742921002627451891964665633702882477799620181128832500833157938834483987718039116205059764061078550770617302777921833903677,46710269506,148457956932,1038482426519775446148692,297762730957926503398663511738679305813,36997412994932236559293698757731931,1798197323356,1845984667280,1038482372476579113150097,1845986109074,1857798710931,8451637449356940001351640728,301819652241779611036573087169730688308700358311,4391787067029118456021074385138985576110,536106156142033042116494536745264820,30506011840789485154589468643829431,64987088914678026340640730752699,3070233959825051595828614080188,69235813991034974528477326059199,67237149145334869059041965596307346540899144574662,128386078372599277260,744508565767871952598944298445717165067019183592077393841101081234836137709,762066608474094893898022070919316075903003308085950422098776366387692676852,747269264306575925137761954350594133332948130449617113324507914451866986230,1377623211850386526378156541195948244707084,283144549279841255679351079270186559245,9833197860365142662722582444608522269206364668666198796054,4586521565243390470136045589608084088605,749588251079109807546496278760353055800023199795594798345700699063552419616,123918058931033351970,4912455596463784758257938605859,303472702211391326654408488,303467979844908465599129389,8451637449356935600889210670,38682441475266792854423040459743572257482543,29857420400348812579478538015909680,30506536735829361033118351235917617,29857420399141067405525622757697330,38433018487753313394195782588405443281430323,297767842154857184562459473043582363444,3961659608259324778411347683125,2614616411533125878225601505078,4912437462133768681051288774455,4516285764802221305012859184952,3307908780684086572792722695994,236621000826574076888484617188686309180,3644650234838908665829292255037,3486193907448908483640414971710,3644650234838872628229737817919,3644650234838908665822849804096,332327446071478709594743429250420483905,3367337155829698736967937304386,3486193907448908483642562455363,3486193907448908483642564028228,3486193907448908474844321949509,4120135273887592216790255019846,4991683760158784831759117461319,4991683760158820886948710459208,288462110706147077643479683010251007817,3723878398533908756920509671242,4516285765982939033117445465931,4753999269073784576075503773516,4635142517454610866992379995981,273838817444890227954842297307277174606,4635142517454556817199781783375,4120096588261364548656664422224,2852291226636452418628463634257,3961659608259595000986596681554,198068764628744099781425390340964427603,4753999269073820613668615759700,4753999269073820613670764816213,4912455596463820795857493043030,4753961791930654664802059724631,11107018054345552226680508951688139331301648218,36997383284371293782235699459925851,69235813991034974528477325010782,1810011367265,1810548303714,1834173507427,1894310389604,44785719597174923942692205560670053,44461379309302662587322272380757862,44785977091124784314196519618750311,45434994447018386152554990564091752,44786076203709068153779755927021417,44461557650050641426996599906445162,4736716538984698386314485026486460229483,578212002633638396551788109022766956,4736724327786591513479189408769348872045,356253467677401254324693241615473321838,4736724327786593931330864671223300695919,146312374128,44217812128272677170821682524661618,44217990394058842542234905365325684,44218069622222537542325996582741878,44218049870799285927118155486930808,44218168734806821381909232891012986,4331965884616519511943952929877265590141,64987084078974747873327938905983,118260847289645672321,138791593858,45515886342906384077954306606966660,45516064608692549449367529447630726,43567685481380364176538565123385224,148459923337,148458940298,148459857803,44867027501375695995801217406478221,44867086978116139380684467528083343,148998498192,140937308049,36723439874639479528639016658143501472507794,125539552712201349012,126332283006326482837,69235813992955435547764557424536,4571900057289818050750904058032910182298,127989809983096891291,8615846824533484254498006940,118693294010553804701,123125280256248850335,4542657041382540230140463385673344690081,4542657041382547483695381073448393123747,308643500557581232610311144132572606368648898469,124710789224084613030,125539504332078917544,37572784662474458960944118410270568782571435,125503519518209746860,125539552713275221933,37692564055711788656312330720598912654124976,37572784662555618309919667941095155195258803,127989761602974459828,4362538939895184885602001949324589770679,7938768968997167688187652026,119053577583770806204,119089610778836281278,120710959421247793087,4391782442639704644331782232165142603712,7991968198422224904444127170,66314175143901789397270967461829,120711007801370224584,66314182397456707098240155232202,120674974607915558860,120711007802981033934,4451598676104722037035680516110096115665,8100778310805555430850570196,36483881088327079429238915236258341493483478,2447661063330048514261707173615736147557169653032922,3049092192575986951805936803254530429003740,2967424424514961720574726897470906058254303,2989202495997901782236382872346539223787490,3010980567480841843898038847222172389320677,3021869603222311874728866834659988972087272,304413576891686011279253352534727829483,281815159004980933183323050765440002028,281815159004980933183323050757386938349,2308629782568803804637782431802339120916462,281811264752620426047860531181550577647,40080557174451183692190109838813169,297767842154864438117377160818630600690,297767842154864438560189097180766676979,25800473008111846123151398953396213,40729594281769217737377141439014902,281815078043705991434781679190300436472,4912454387537766925862673229818,2983762629694529639861422054052716298446844,366887292624202845604939561667837634558,366887698529956572476976893442519869439]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 532168327105918944754557219020848140132209959840461714058618765242429458354898836733797518639251822586226734864912396091577838541629899623238440930841744192443621839915222588973603650010524045034887109755123489507094052151002150463965953282408138405244331814463633480486469572629043775405036573479862544557501541921248438460741953044859365743554330510702321266097784526156974153108459144394345279527251652255423642949373693689079441142472931218837037018297672642837169295095453383727800080216946266959556483850360244790073730341565923863150022801099843011092438324456344843060963194484035232185002926927443668199385412540068453143908078635660049570321015119057095672188061752124524346683654604669490664624496959582498228176572252908815409083842207162897031284855181055519083938432270965331520519880372533179491912234457785197886617745924026287425378211691353857064715193262843066766622149764715270698979443221974393418905448491011632172670847404431406592949456602808395643191781385685420689711390237709818026765060459597670600642088718959709554559804911982441201888024714161968298980754239547428305458929712014875005062938817892776256471790620893674678149427653055653896974866617417720158967539103476892105885645412386156105624773227417644422455520130614286320294917482346364739641267109256396910130808332990168102386261216461524809162110087164658095993596447418948799244477741804930333544087001661920654276505172105250247742943092459098626394059283575385467473818792704744014078770895764378189168668699575912541691091970315049709807701936056960037088742950033195002885302588809146674308014174646084771816443785190385766473113996142761962007369040965271552601275728677421716060888836403517459192690455706762621509048399916440970656968700127006765432666534838595782059782397840220278607452274263860023583770439322787266176934850897830552627241265259790914210777342797078650722786050751273244691660378160437397610509940809277832244500697183800171470235922727915878385738915389036797253147280067438736528333951147265483377282606387250302646851003632302794139522856305090487980367049500646663443494254570966167713899034381729001826337720363272230864386929359633238191134942297262257066936229437357141480022186203003274032143049378998195603180970756837034848511855944877050725667414253719306885257102316132277252410465130652009112537907762702622450434304052658012999518529397021589131041655077215068571178516954307361319520164514327393745424844103974198916663124862206474623771714805722133083777428745798818441093755344375673388258260512255195785533232699880571351392277327916810347578275293546951471296098148492937248026411869361089752298830396348269137850804945921675404844278254600233505141963319505815753087385682191231325555461714727131370731026337918771619226212594935952712071661861635746641428438955895351926727905292063728863270412946101339392158120045171612162105652867332386162357857550228322494108640302066891263208960615720883926575450908350229181827887698846122075140072719865232711235807524262866727431606178787585222619414783668681859419544375746952966701548596625395079516424841320679602508841593096730541804997277367570962587919220727586267071160007865203248468444484397207638922346019870084706776546992128949073960170035288334236745770809725400947932186065220743750188312309944038201099577750617581561556170917018489143051237592376582508860783655714901592170165144452739450291960146320393308585113675966791592716536172263584739061020338013451057467263656956153039128385084381733323354265232651708564601096772626679644661757143645376140245207320)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3005544026357473576047363135114132470999040,2967408469316297797656129390274429104007173,2967429076082324593615180072895991424296968,2967432401262328468139465179081774431315985,2923821084786334027067485962253016234272788,1439801270833192471286136708969325537643461690304374808,69909253375505328485190044756004,8533844406189608695457753126,294816733641491241712780483535047406038317901880,294816711861425916779041456481378074230758942779,1051738321682768973375555,8424816769656296485252343877,37692564055711788656312330720605509723891785,8615847119681389467405232204,38803245692984348947674147566317570931697741,559878120757249813249029002637715536,317876058045839865010221306329915910777189345361,294727530660697443936843255392368363638593005664,294727666776302830563075301701382342044448565345,2308641084900990620323822835560223750760546,2308641084900990619114897015945594576054371,19784816082871082288659580152102917457211040490095487076,1051739150345117590464614,536331471165347983835383557687191662,28558900526089675608296515823446131,40242687687381390667784776989452417,4586521565253371361702783968074458278022,409406405097947717379163729734332333553906617369109751216525565877023116307819583875209,294816733641491566429409398266485777799657400461,4586521565401924166417029601062353184910,2439314167962716772951626198374783740029071,27474754001355803163910941322876401941839926763913642305615636097902662041771187583952934250640,69017936544120747600095080196241,4631715641856393127184630365823930837139,8424816769656296485252343956,1038482426519775445100697,112692685562221422453917425194896618833640752834509375247132830,8153984328740476376199309471,29856974723799453842295492120586405,1041729107541934894622886,534546619115390933992235931892721834,1048517509358860717893803,69909257002875335211928843462829,2415424210763712664900197061250953437433021163743407,576495772315336434556851234006444208,8507248038050211569595918515,38803245693227757678421519348375144378050740,8507248038050141200851740854,69909253375505382526183864838331,27585225986601521151303505958021308,69909260629505039838295317293252,8533844848983537250785601734,4565774347430590352562120304839,297767842154853557047076814216054712520,297767842154857184562441458645072881867,570911811031784087508575155484436684,51427535058807914099621279434855414855743329600947376201017549,317876188716927786628864215040127484164979468497,570911811031784087796875900380326100,38803245692984348953718776664379713098787029,317876188716927786628864213859229603277596174551,38803245692984348953716414922621553858750683,570911811031785120832488057880520926,570911811031784087796805531636148450,38944762043685252480997029288192231,70581019604872646303198287341802,11419293827320306645432646288603562035399108848,49644464257369635466944036182754736682286114802605049813855449793387671073566337266,297762730888598233683335595109912684787,111085747517962432178375463102555456231118549840726582411831541,38803229741518044597930287319503132826183927,64551319513739737081937863485690,536106195756114299248672129610262780,40242836246230734011486512979814653,2967424424190413453934259055374921228200190,40242836246230733993472114470332672,362234994718233369408034506071582583042,40242836246226749388602029670443268,366887292782708737477606301156369901830,2967429076082324603288062675563905038330119,36707044506083740391651230061104759637649678,2480176932100016133152280016235449689840761633351951,3021869602897763608088399082635996689443089,362231911494812392124038972763471194388,281812643986190080376190481306280536344,2314082280026759870725047651201911092259098,50021930196620957218560008891759213867010840393587260508088604,281812644075321763204737861099017480477,9144400001793235046122191244657970749312870689,1341085603037057392298968837534885857790335953024330018,200234333436561031715910377844959463587866887596324,7991961705168310958681958693,2308609180265035884173507778092547077056806,2308597880853466532602515460522100334537001,69909260629505039908664060520753,2308629783298970550369242567064440167213362,8533844848983805534307723574,13364121469896076758275440515008726061928750348742854093112,171016477228976841759180617838366397257465014102332,85374812417503805733884641100555489375874628401213484415985985,300704261052966534804700954022097399163555785031,111085526832618237363735417769863255645050247288905900257192267,32453915510864815857366645963204972,29856974723800339592255804840257902,9833215819299001724662858401017272291538630223804027382140,124842825506661605348841729698996868351420330632731820802392156357146742958109131514587538,3262538640393534770286579179506868749470263444962926665774465608329619,2967430406040942752696154964602677319805332,8507037007568299095548766613,763346333273383736228505027904324696842815351505037728,128285187791122649653756601948897028514,300704261048978850817346206403277891591657859493,93181925666199792433888415922858827855506254866862,2967419105087613117273942953059006972078511,38803245693227757678416944285591501492627888,3971621164245460279932369250737,169727697494862466806919776173929109353909169827260013849010,4736601011954457620413246537179756079539,554506273035526762797588609878534581,1372891053782887943859381165495222195047141442540353369868970425,2510084923373220425679951425082609582057914,2749643709685561103958167148714574402922939,13364112482025311994312601148992771479673917780395671005636,94225426668936237932272411715735303750939764700544751817183437854452166,68344497156847119125100475820497,90329714375532847873319195820316112604389619064331687060526821414119900,88819957362172412044817842975443013286665938976669415001585019240163821,94521986082274772361389916666347665174140195022036746081338432807873017,37692564056928733232531430946042344801053179,10873532886597478226452351686126390198843046799748304817561264040447]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 83672058059680193551381447525485517975230819094811165510801996142360730270296219341656890683673293278155559257622599377406996913882277064443064704260454193573669129422923002625798309317440195990486505426506111970298307420316593997927307622980086180158238431046912810710568983456069644537509759597403562747563501378159745967629749000422772529750729197765201537985004765542997957262022378242936039909385883135230091073474184471757112204381734575182620805044986972583022728515459928879128404912123949697127898832814907619657650535598279248041175717805238412774139977768304834792128557862267860777594198118107668311632418760640211293159947415868075347408301425339919319398473946903789996069098680944702742590110204139998446689548613881533907660970422948129232260344734795868118759352290558793777478687307923191392737971819796534801201598895187219282234495491537919921130197510323437788587735401896385635776890796311698989606360137957062987036324977372238293289782928330320444926732177143622255814611713942986643672726356191283376581375056308712890415473265513311914184626947495540135634752437754301239463326885244064729211191292055708887782066762532623237799939985198475380857193625903614144425762600562478038370433944694534092013286138195820017007914429554075536286529228406360782363186229381489060737490520291658246298795655222936437425702629366975301824837604704550672387588604633687686350058178813862113192834009255979088361144575653663560867392001242953430905267265894427443215768968149962862957720488249019023367579396853389793141122886202100755103027465628731639761642854371317993765818499095256011897165286206286990103244610220797218963390408734765008985361402167039937886776656742922594109522289403984223666916993364843935160925400301457394933460243043474197335885392677752576795976473017116872852976356822496048990105881332930357578064112533889035076395574191181911700777354255683869839146987108156531536605997255850262863903815479073980849589587352955797174195997121012304305902112344902576746032059874592949901792435819889018953160782617816055971110659477032945747205724088412103464235599609520455660576482904853044348821496589380102766777844515678974383184843160856660997834497280644227285000132749686906356879133411093868141211000862371752642834495184358529036359014329096624905162342342259776529944031163147324756456878549891110487683542033428592683786534524276734008583722447400156240875906506093243648841123205383906716700350083809489505506384826673188800976510804905786868627666907503365775689770037967491003947985088211607201826847519570265060121895239027986810156463470738477976929166056769824049550426063723666024808339218862530536564987201481920093026154542573651577638545075974769356699015816295787345508368906387599538371206720992134069830974142556549799111581165585039879434725007100332209255381469496478555100649508283844441644873643828301897373149229240323730740096389280682018256495625199862438990641277923519611230114326849221793618047216059784224430276495123792346028899571130133625127704985649807983118022552847477844750298036734068438269599748642349770329525713264556313989850709511119214950013336504343104561914906400938113642926906548170612315711716772853358444061243711306258952129189319062781518426735783687717486445617033751640272612782497749389866243107225899814906906303433092015045419500051462648478962108084247164956059011715162302122382495575804369727353199766395100243142588023258231344980)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10873532886597478226452351686139682804220677219501628186577313311234,8507020478871200896903883268,1372886670303879217459770240758213183733984277084699338043664903,297767842768886324823196555219233155592,244591987919657471765626490882205592074,4736722380605930410362078749169836009996,786912895322553176508943438463547209446878797117092248836019630065859013138,281815158975263118242762268244865985048,3367343201196612512266693290625,27585077433796806905670514036091605,317876188716927786628864215039821223995276438314,249909548930010604531152761171725691692,2439314165528827620513425747496708023003949,309093609748280512418350145733813915114385863209969451159629938019489451022216747209974802851484583472172000081980220,567164734880621997902429308996135742,68632568461385375221922398594881905065655455600481145312811147178695991891192881939747943120734628674,766338759793916995195297696270913834044454679795051354,2439314162932590058354257566241443509447515,38803245692984348953718776376078966323587932,227086120083921906850537129645236485921925100184892959230790711511391477541730,729932077483450281879882094064588087311442441442853537436597830074172025702,18323786504437859117890349814670734721484467121400985122862261053833319749177137095470918538472324,2532094851960011190322160488370633238474929163116593161853031990467891539348872412728683943688445833276331834423157828598,4825001559122803555513539952856754832651926147740269282615127860036662295340699249945955214214816202161322588388943406219681770495]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 524516689113959074579387434972336054733833624124830185580602280137239101956737030212905518274862701484610600185874936163867721597487785776964157474194841907505550490687146173278368327450725246418710722460745850045580226632981221975084528259814684966010705472903428196867996585072150879910038920748028290831147338877952513409487926291604012822389476894027175731806691157740589949149624798350303015071842184657005755327366057793322785822961873516959975943806730781423738869695423733335523335615213390287996570883690484998667979312514440872042833873652263882049580880891152337401738425941228715727982762660710150068680566701581057695588962401253715543522460734876956851388337940818071619537404920124766106754295810682909354658703337601805866929828922197090869111046327594711561308554185575194777778662576161085967275696326402154157592952041276027294374925455581828331557586711283034711250863318502135649702623976023542582454634532251278262258439824424876650198219970044745431901779810011967917356466944504628309026327153986503463207064029972672780124996877785073181731216115054854015370031650295572071549382109397614522656035552532933112290331296174120126107495367475803296186462785739640824869974479077935257503152711692437731423950826506490190824399397629228023093563246142865576404582643172720022766644411185536584927557678775579536754311328278300097446320596903039654517235535648036659392099599391242216463275697288497305308685346825133901011639237946358165840338311001785094243972225123224076458848665015106283589507337360330330048285731232190007132317924883729894560687049073530346351419903314915182257044914689463529086277175960297522838039227270026841295359645204376509214162873270584070603980817275240794391362708136708872859199775961633918445070546801595401004517984932545171043494820564265061637816360146360928086550236278696406025079873249438884072983298637171332981105405831220460814763661816196127220750663087191765903490045245034987085009210778911250850369203570525712043073252854172289929959303191548904750038968615451183530533621022916186091905362543915916350828089426935057313352004728620756145833001764320534210559175562601399162756115822205365092871327356249496633444233151243962175805269927529261936892989212336589064044341629232111162243957263072700435734276337196708637136006094851170991647848358277966737779718625459551215685023072732468465913259545927631888580870449368939274635547770211597510650169187870476972206519625362750558364415759168353070408499885284111022846551734978286783787661587966998123738854723817952591281061249550781516722399742193975357971889415476926888705010879121531411675375616128178528231512342483451402718322004144504497607650639767305240929595799104182525416777960850214968603440614024137210448951172535062331094937492037213676190627162243687428457354891787525126254262084711279463603765471529016013452856413017136340913215760212345941430485647412)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [745381921771748464978691547244665941583890739371453528,5980508204441517194231661308625589011922225071282332272476018134433009636584575,401223694936985865409226347337883989940561420430082140343200444963550493111749361904768,8580824120582029769772070412577336785301449854563946562239808563306578053083433992088206500856534079603249091709086849,45036969968684639349977240692189746818624905173064483592232467424718729469449463632393033266393314325270835450685840479595650,368943106131682348102526690445199581747484467786349603937364682299694532566162528196218368442388530072842615469139822761411193987,370973870067805991798506974271476254381837326972415875843007123398777507156840476650593349696859335427894415672480694518121868420,373681555315970850059814019373178484560974472553837571717197044864221473277744407923093324702820409234630149276935190193736100997,5980508204441507321204317381389336082107129727179302376059938889238291486452870,45615393941376106874060166586718421478474759270658229659106535120583834536781236059990073825528065199512477761207735918111879,46359081906265136547881071308255288898281714538993046030801765015267541051922086324043411687272744894966017874735887196204168,6364974125912620489427004027372817892398592694125288405480871359706115564743818,8497326629944741831995251145783758267833370662007819309485017121247734900086136842786794412486625599515205360087575695,1295742127055402631075139947936981407843114408405645939564468673085142268203202191960664739223190068939209343840914380175175646107870280303094928,70980021319674951453298128414704126079440804779026715246768968184989987628751926360068027992355482344577848564917939055761,1048516986879753303567510,27475666090714073183287531635636136767596593002642710057875423207208749466909370149538929683617,300704163041010794021153650348549754021826636965,69610100987427435176139964369735071715948812796045535511537335504548617518612127768722790683655741857243702658800489180331,38803181887768614319261274752016019553135790,4391782118101368124384924857611285802161,49644464257369716353366055863958944851951252591726472745219662353378959734555651250,36347989610424589054654002088651955,34400957528725801118401359754046644,36348613544293647046421249882336437,69691383182590831029883487759542,38803245692984348947674147368148183620693175,4912455596463226243725028273336,281812644075321763057163908501019569337,30506536734620435123429530490547386,297767842471780715394705284837880638651,1116259765843900758838719989676540389764284,3022381925430741803045428183944991911891396330085930704368224472453907374336450016817865533970877606852905068903850016752169153309886,11794852010665512724776031919876714806590216574301188762815,301819652215194402123391208030701231263012990145,126764632968600562882,69017936546041208619382311562435,4536115777825355249546074107077,2967429076082324593615475382930757362560201,3005540701177430095905482099562093550939339,23951942326569648874624630880907594943420280012,24665952808803056385212735564969915102562200783,8497326630018140506941159967567936208809879149446143754074893821158936694393302953550909266128729820683729288676093142,28558900521253972311823613499911386,24621389435347596529836554104179475899935206620,199140794345482287699634967885259408577796373589215,32453915541088109462127916481752288,92136368135488820409825533218536740046412969916753130993822094737583332,4671454717388059827356609271332144757203650523060987185515337344188184269986762143948744086374905603230547173273526085240494337257,1393956765624632967168042540991189985012975,786912895322540923532787192023513367531827300385763813697361453593370143984,786912895335718819905557345791062504869429942319556657964082051765483187453,298741697466198311787353095066319218365775850751,64987074407568190938702355213568,36467540884518284806429687128968093669371138,51645351560826575203409744608520870425832915511300846365323932361972858171926097161,6446390549233829694652551494033813957040723742252981654820229950522601628609809,6364974125831742308790023629700289311490589515365359961938175974173698278141202,570245937191012102962794749159907541873021884198839619544489102509708965586317597322239381213709720856591582713456055908674837,294816711862090774254985682672658989432220790045,227086230619795390423370275318359020976634073725464161127224875714747849354528,4762839259949093522204580555025260750234610002340203167392792713721509757636449313684406524362350790575405483363080865801557880105,1071212344503995057480798116830053207820316292384261438618506257567142643460834072332285630264593854978560251505971,52808835902452207524431703184898058322987172132495117893705586971965050297358855480,427146182973961833623414203075699639701693846455983851363889954262282679756801819389241,52808830472710132814944750975264229616444274409975815230449419395042200399135223099,3049084216640055236460821452539610069577021,11419370053895838861995490939502920824040467777,52808830474477060802346255247118268214261652731186433168309438481354326358322425156,2967427747260402916223941404964564476472646,52808835902452315364218371787457236991047520211017812442283277134254974711799852363,329669233399483757972621903179025919310,2967430405716394486055687212578685037161808,24309140885626566414948165253199162035877817681,2308629783948007657686096020698923003030866,52808830473593637269963490834503655424992361321642055870281717814268654429017320789,1631361387635002802742304345586505555779840617553243478,52808835902452018801514024015777083569571624629965701423729157456690522845389892953,8207183557138646914501291355,1399649191734169804177278520448147931104536038968980353826532700,2967423095124686850580085631982524537351517,2945645023641746788918429657106891371818334,8262797686615782008771685727,1399649191722197182764263763742223344950088545193500437735648608,302755777152102818617428168497092076184977648994,111085526832618237363680970596908233906051584955876459606551907,124842825506661605348841728052086117620891949688925517918933874477851612776044820137356644,37212286064125713933346910029256391810723173,1372886670297890713430349316454456147830887231360035798472830310,659895943099985282075585363685380271445130847971345923118039412071,40242836246231324685605836648918378,297767842768954025997260547760104418667,52808835902452315364224799539634272952149688059387177092693365946230105883141057904,427146182987532544310613377379071209007441013162684135287420824969578174021879061392755,329669314529127012267150834990901013876,329669314529127012267150881179784621429,8497326630348417752127256405893604161210593664590169930482032943178303529838550610096527325949876206185021451777715582,8497326629963096540157398251289276507322629062867026194334855074189234562248016804524785630735049375409086272198782343,69610103450203569577102189178292866909893453736323834431393276638326790249013709511923052264888430318939916923478185454992,570245997723576787499538042241977519803974745820647578469217879860270130096955504829634587900892261481878349596451868892048786,292765342768923953959726050523915624002846043539,313496024868202528369443055186758694638964665681669648515042497075159061498469171065701074423789927627036618603699755522955471454948404632,1037271317134167058124682403721835511147781868025760033488141488548123699880008590317475337957067544623128718192026,1037271317167763229257349466880197145356308532197584715946661231571623536394465468385177752137780707022202824928667,6277775274271529486026292691883628232864346060318474874269,679722338041307134539785483281588874436538804630164474297766560284228972833421085139235457236244201895366714173009311,297767842768886324380366606657610853794,6243551868223726130357548313706918935631821803872596171565609254403128248348067,329669314529127011824483075406943399332,8497326630330056318715809693147007850570962973394476592604592269133467437154549167090640977407715855718070183866248618,38268636246041238861488764654594974670814683306059223552234367458678476709242378492841366488301344982281536546913987137438779908926896,297767842154857184562405394659655298482,2967432401262328468134889683972356111707571,24309140885626566414948165253271219629915745716,89075981407006541631097665012872628378393370462450701199674324522479029,6446390770103232271253457921293777086071517186110968050434748960397214450036150,317876188718921790901635131130987255892928802233,28558900526089675536214732529708476,36348613544293942338454814940212669,2439312173633945272344174482106995913534911,69691372300930018442830211558849,6426488673427784504914378672337351403793726213085441672480487106362974977240514,1860308493750417485826651566680203884242944138820102894512872603399156689887407555,786912895322546748756766402502445041598509432466682160024044498894517808580,6446390770089712791950592691946001549900093702817733748857185722004468498804165,8589247504806682855256206790,6426488783896165973564125230985445722862109410026369636629706197114516685303239,1867721903658614117550853169897691844844043135397425764257849149019239870005095880,69691377136633296910143003405769,69691375925493147428529279970762,38313243082525698025324901408893797280099787,38313243082525698008399644209923057177963981,38313243082525767351176026633343068502339022,1860308493750417485826651566680204980324516192116683551813117524985800781811789263,1882544196038254774724216276682321656899280238071105879254165758945075210683002320,1904775371441559819495260756805852328900151818521362632670257206647181660192353745,49983778503519542342670346251612423335817329440597347001779848970003896300011105746,15603919843753883307112562222089953884058176661345815948138352166312447929838068674003,432609983715603465411059597311130828303990001273787401155688590428864679361107202256340,38313243082525767351178093281168873294507477,6446390659661771243301572092989907753467686463599990194131000839404080918015446,27720689335792238312404868504980219683682618898443602467193864561006587351,229802758305416452849584236379881904146502070352071100508791517688922747547096,15239647180803420043891929634244221233674489112004903399080660889844981489255160327641,15603919842849257609946029445343305563677936207498717613593763173020767259409990659546,570911791224741243513593725497486812,24309206231140994810961018652428933074285669853,6364974125737375899576852905089355829425413434524327215583467345230752884305376,1882544196037971581743794064423992558902047446129871408694916929122451919898521057,227087003615277627063055891144047722091955905979302476968927105834821357776355,25077355765008415100774499250395463941079248776211576442651432018696321860804883374170944817528642543875062683702924834395670879234272752,3644650234838800511252675735026,282481315050366579548214552828568022515,37524330801992881592256550928007183007804728321098928488409930153667370061347184108250039341493412848975104899492585696506988984380920,100621911404293906758861309672484255243573459562968375479964999264186436756869573585723805042206682622,237863228489589818399495804347036659794355057631383882820726088537841156243186103200311505529712127]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 161770661335006764682931201851354188980249924998971434291959492663966030373111497900781255276729389028779157584758235778125987245298384733665247684844535695956851602325879004043920880101975099317280180560145866066314043295964662090160368474510424722585152261862118088925352118858301532745838134432536414461728440874088687880759191857871745950762176689345929608794862384647194346381642536372701450216742032996319212447883522834338972768434692639073657659046519075121515229145291118839303339337083500224642357783334004305489267052038224005537249571353465449307247915219688565027719490005427138340422508282483168101575269380403019742360327006185599109174172981456960129801420735691661521416642673024995923722774068545680786077265477483499750063487260342166065722022264874828087676156567654223159201390878527849478282582931304555837716480052224207932374079184367372986480338905716939304034027171670450586041729407016054150397030785526798245631486939353277125886630000467056268635004580047080118617309623757048304806491525489029251093503480468232921880439886342537647462489868600339360718980533728493054991048079120815818470285104419421334092703932892483394556193214513604184715839777066481764748094122647104042682452690037845608469543072742873683686048045885758721384059317408385775955374184057506005878513759894122263523720139856057971433988769268279180932767955751099349296771824306110469505773586194848982720712597171824309891632811122666362693491769022272705687986326280950356655490005224130949208713560181453371076570543752551824108148320118894138101841660056607672250996378407474587691247890730159181224073925207385760620606919259269006490370874606719276276137325894722087474672716933379278824928278080640135098503121779662418009156763108716755566972811703270750802309364958170156985087679315789566919414985924161436568532480607866911684301724488497264338725410545635915237301475948300928114044695583040452543051690205016953814610515057153538302748719712047530670262177485434997401334624061758361865296563821014538008827476979319981742628554917239470178112662282149342430535574736005826944101485216794361324454577951736556108691776741067866749263126620357730981579781719206524118298381013417187096992392248111642592338549866149629099933072140830271200428079254897448969646695509407758316576780541155617923873358574633117472896052197319939417247303294682369808158968322569708732511024004381396165783716391844533831958778162844727032048495707756535405840915542512977293779179966764467957302341262998854875505109087042721140455558593576107268819046834708200599998770140951094412320278484971112886783419507704485312677840482590240576495543527573121632615966780968141912533454816914717017934998826847108115425264956310762166977375357043767403286129692658143990478678742639573181492114106344444787964715951103461779586336472389951865987688470636532693538975981553920785333744239851497210971070993659646767469926821177343591047062441407636445003525960311801748785677729969380779339823050026782422072215527058602162440962115451542013115548010273608596511660382479971247340528151817188498506820322179100004748377301113676671480939384480275562453664280477394076048427310564132407656098237027080050986104832251594918519356826901472706080191349801784607480499858788632431749496776581485094883434493616761131670042007286339704460352017144189082797202694544693254570049942641456742250445212866540017597852492974983928426381857511408351345736310109872440601154785263439411498566257178701995286463097569015382878877715495691025)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [44866680884210063057158141417631340,309096014802669184246506176338330477788968683929682332259611241460321149057360638511419250069203052052243119199071901,27720581496005569709845689836919871605159924349865912304903940146565590700,1037271317134167058124682403721835511147781868025760033488141488548123699880008590317475337957067544623128718192301,1392048758614878501166485001990309781009260514628600270391848112759202827197178529557630026363318501380790261533264510230437164068542,323718858109626014010179652999684559375299092678107310076287284727059370538415747818010921605434176941330534632803523602465761065225531091,2308629783948007657686391240668293463551717,265862476152238097264488883459977359157,71879655311523996288464508429934073159688298671762056192756676600246610492777350046559985239558052398494137800216262324057,2651900160561273083512178606477458507280414430421406905957806402347038905401355538257645735343813388261639810636144861008913124025553213566828,588838136294762893062812249175843308830146534611737115118747911842187779171015053342434276256412181059241928041269515272695669,4823762425948994514718387960562667447710329497381420183057159725067088439666637573074776291150845140455181193457456187226101755774,588838136294762893062785370051185775467651267335836665566291349925421436052226304010581139141586446975109606376988922202926981,4824287304368010586814781497536379495118459123133074150426870305402885579725421636860153097356184227536760081769353597547496714170,588841021181603379749664534034057099470289774751352609251226387295203960100424061574795292406205885971853944944745639426764764,588838136294762893062785370051185775467651267335833951689402054864412015931330094812015471541700089666921560080754910154567661,588838136294762893062785370051185775467651267335831237591252467631462154840615792170779592267831395592647074825731214877503480,588840900138640344425824393912845911829108165546393570381576427895368202205407753460895047921747556979495537089482187855736831]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 17130522410696878402142269293702237282309326830193041043306326679826808820650657337532988876265109312258540210992949983068111105297797010274461042719307772240163571179249657503582196809853872894205830977235967024111026359013630936696020483893008355587274634759384598272816812789871017158913959145384524443390949715922867645033189576530285276615625010356456801305569355560776664285595989711290624148803254329422362017184636466505214438483886045041025625957324056885562878482929578832923538975833206304537744323577714651059090716481271416290331579614356111627738601301610340733183892653991820159199120545229368777359739527890607094612416293578502159750853956177773345797450653654138985178478931726305320518687509706765046618520912263738876756781337901191057872383804509473914610608787447005311018235218176305537828228920324068035779341278394819279736035263042003848030206775210946506750470169852776233773407990601061414424440924836039049407118327683417759932637834921530589793607611764496855044847165180619472808002491378976422338779252463364871471063579868315948330615382571450446065288688513323520965883046570788692401179930500282720116339986283250622071972411079621606713008816524410069581996192917333173118835512522093949006769506542552139717757142582807459914157722930907485327100383113811233422552561357992824828030610118502434091469051094402980943690492868519190485069831528849573945948773610480635284904230166097829094061025160215054213629819894835571812709500377338585159532083031546508362976491943295250244166920234530475041452972713455625525152011382801406553845788231363362792545227001233907012817296307966869054811970496011991107959174250369874183819268482680676361574664585002394726685825190293814453164000917639451384508264237377899011172750134697467268611187576036439072891555193986814237113957931996752704748918641110155737941237980975802837947300096933574253654387951540162164746865588704051278378210711491135410583314641166326649259151067947086532620772659371275710578066060116865350291043322918767346309876471735589824657103405078116708496085086887306623721265061739040491165666749503211489344224439946065448281785572180468072413933553513016055597917108580920341789874738952531197202103524794868702119122650578040814138594256599801623957926254883240210682884531672846229788513320081493172405447117076218231195489464582683438825306128816512950127462991836714419553784699905665229127985825404527273574412703891003715354438040458584884491130099206633161863193218479449538757086443240579273066628764281700090322559595591649669964127645037640561315867099247212431144409534475368783737878822722544898437306378827347119336257813814573061821760825578332035155266479899488843826930746745833701248057774882659559354600293235814250155129884645676997548928275235551769772738163904657113)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [32453885830527166613062892896104449,11565997271273982288147222759326640095101134335128756141643092928024769430241428530746110542805060316526590129749080752450512829735609170013794069082686992536,285803329829580036330057194135986024604,8497327081323677926892357077428328480211603239297343070238437089639500395971786929381153349270781197130134339314626718,313496019306613475049363214148323832447358964655299658669049230089493624515879838673608841417743660248127943304179376212937294938770616490,38268561107775602286672013384093402433927212250269339092761354069221306583711510871125563487446314223962819428088834770812586139168999,51141424387029740081727251277780224758559341876015217579017437289143418633098211564,1037271317149845271319927033195737607111760977972611551968784035292423623586755133415736464574733687076029968003309,2543598328686016598966257459112642355573504764615001773359646822618351349876921292807371859267576474316426253957878337386792514037014260199758,35992595757030730907555117495721552150376784,575864912933115137696131207465562835689440516335761938368204503124561713313941833475113209314419055833232119685811179188498777,21453060129267774099171675846635436059722446390284792877505810248262378081228267759814594183691054117854613182729583900900986516129538327076516188,95651795799663459217638506022506485854152974600732144904114516440592366239215231527126872247746172028312376930951519398753875069148514595170,575864912923264636147032587662493075664404612884492003550480301670906037403701734971890828138870940691820728485685107749925224,575864912907254264308354032131042643811018825432659932871395723752467973517068245461715560156712057900936307999845317938884971,362234832399535420818180432880251023725,697741342592240186091691893776658541458117011074909006143455244682,8377999072799042325025176480357671845958780917516647111277536002542010358464593594513076873441696,368942858074273877312268613924005608745742729228862382612016828377153672141008250374977200367572107612391399358379126598555251106,3039016589670109733454604003319823811781649979948446398003346044672403683173962684428553675582840455780408994289659147043643695673766,159822235992966216088657736580197933746538816949665652650407,1037271317134167058124682403721835511147781868025760033488141488548123699880008590317475337957067544623128718193064,11403541418213943771048006687758122631375043401949894863580681150972150208256917801009256376705943841216722246454981179160965243297968553,1392033864528069307989258628876723954025273852777086775339438396179185364445177976569197610392172305869136476338234357091146630541738,11403541418213943771048006687758122631375043401949894438569977977990337498504331615267760197740251091277943308029923093781152694798496171,11403541418213943771048006687758122631375043401949894863565857954077510032520680897973754772127467861343525266830520157187207325716427180,11403541418213943771048006687758122631375043401949895349307196994099501162441476824399994289256600359554989544657829742602573272039141806,11403541418213943771048006687758122631375043381577048059043068178671433066592534692414958832590091205306968632487767397173562444613792175,1392033864528069307989258628876723954025273852777086834630415839854590060412314490373148575001645449640806523175616696101077782737328,15102190062403739039234508467073102713072957665744844777006058915045577213190232947804813037916710928232881,581483888667832250787222487583841389527981956140958328732124017884394162539450479914627317603156635754436644988023877734085042,1392033864528069307989258628876723954025273850289559915366085243194565337013995495898003542225085914997336801595983140473603956519347,71666098902067992738764160065880568613785804999920274707208138314016602667914059659695132533664984444994445396863487160756,15004118660417514776278728901759325039017334114385252355838999696862772672384638354786190572251691777896885,1013791432450599086928649146837855377965111176285638606609999153252941200226832995800271175316125788902033002181046,35988368146903161076877402135587592096297399,536331471158091329864691399434285496,7991968493083681950412157369,7989550346296547512709919162,5497676998130449139400151340420837756881691838936023383636958187303712977714539937734028671431055094193148392122680979899,10000216203717080387650915097504828249778511329897158710576921898519269705685129202157983456802404951170068924,20586997794061076181375535692436080159481171279435903421,368942858054103747535327300026465557540184981358596607263972165150363380837710844369589915823857630880120179704867572900568347071,368943106131682346899944402867022904240412957837825159518892516869738016165793113232684557455681867578151872430049485377543188929,370973870067805990595924686693299576874765817023891431424534957968820990756471061687059538710152672933203672633390357134253863363,15106670098700775843408604444759796381034542295031671799378967999690156399420843069539555598781548398227908,20586999986313532177729912997970582788823388538382954949,1392033864528069307989258628876723954025273851285117088344873480355761183907339646254645143023351459421417497532258011603808702017990,581483898758439775145121148353426815174135554035597807638352881972927173091651384153054034305257083737730505617168307622883783,70981920000240646655205726592934716509956087065167676680938864751666437707501907101561517798777268994064302806833087754696,4763516511789136373579106076884352598564799031627631352607472585278760766767023393887481963764258453255357868792990086477144764873,35988368147227877705792133573959353435795914,1392033864528069307989258628876723954025273851285117125398342036296943717039279983716482429430797410628138012171311906072496869323211,46359081917350257611999117940820048656705622315386726988073900405056864343441307527404193026699605293429630836326691999166925,169926008853524085447907547470303217044100811924452774095704263315311298303755854143330674766376724584733781179309710804040921550,1392033864528069307989258628876723954025273851285117125398342036296943715432072214254527237056509923786076082931799735717758679232975,123735291882602039134731451542356314921028542684391656400508436167364171057749819921586194323438895988327166416,4763516511789119134900414734964921942437044116910166532306032206135376512588836425777400096398194483461383524433915733216011071953,4763516511789146224080288206764431037446966482033692664130868017390225670491085089067240755945159711532787229606669181760842084818,1831557453664247409213786131077654489666991753690324060729653985473629939695428504729766391888037917139,536331471160509181503933858634117588,2415138503574247623345879819772309110863357976621525,3066742608285120648497796723934228815797385074581073621396261779444516175105457902502943369055396831422982567916819358207085102870999,45698025948560009013047202632787277616877217632422445768789251609782458552204996181579003816259890008582039624301668640862681,368943106131682349004568870110472645494552728972982277826054803743508702409259429065101441789287370269676946697319747436618559962,4763516511789136373578739108144627967686941446130241394196050401028558683417734027636797881642506857966223508377758980103844508123,125405155972580122841954658209056924235920596840963502262387884552432645530391884135642409064993814607277699548,1392033864528069307989258628876723954025273852777086775335819672521149580286586549660584969879478839036284540527410073558465837642205,169926008853524085447907547470303217044100812045869579860585366285120631583893274574163960879077543412607764223209003653764592094,18217787566263442892275374136521236825109050968997479687273436098793999133565432448799352562394485385716478230957117841705383343375364576,11403541418213943771048006687758122631375043401949894863580679341389404640801302945767312190842813371980833295242581904522829337498595809,169926008853524085447907547470303217044100811803021139707168242580859908696492366330171616190242575302734782374693351434018206178,169926008853524085447907547470303217044100811803021133374457024664006359956694746535218104643272261250722577954388956884888564196,1392033864528069307989258628876723954025273850289438476326430750586508954238177153900260685925671433345540330263045328504726919164389,4763516511789146226184986025647366081657984455388653432461954510502109050492086967232214315335617887922325012871502808061740954086,169926008853524085447907547470303217044100811924452774096477299352654262505503057524430420373253033071989276366126789648189600231,4671454717448589931369948045992884510909305722725453045559074294644849139332351188581528766414282491152386743727112220432616501736,123739399567896706791454744876580455706796868575938433147907604525848782698981649693119296169698601621868622314,2568159435720315111741350903815093834723639651899317605026822624989904182597649016676030795102513529839902937498725611481279080053924629164523,313496019306613475049363214148323832447358964655299658669049230089493624515879838673608841417743660248127943304179376212937294938770616812,82973918217932999821730783287887202394312541511014724341666680684284378106046621359128075144032018411915961283053,3061200654908253796481262115526790031870005112033565411183632113210617821915509624517075817758919553321802947560776998616009610998254,1392033864528069307989258628876723954025273852777086775335819672521149576268922673952836655748780746577590086942278570281214874333679,5013505148093888342979217144974775758701161268280155043997267210182527080830326413127503745933580700121959608552383427056,8497326630054836484797001111753710010949379039981242070974091585734298541348744152775532710553147983350323897320976881,3022383956111945044213396683834708341506491222416200497606330604965765258916009104980601263156978677283435862720948111690646975263219,169926008853524085447907547470303217044100811802984079906011565349497630934232789234133739858570820342558880111307426619061285364,4671455213351531192694299574686752141596278496361903734473593071203463835307000364371798731439830348537208565826306127132960600569,8497326630201633840703891829150511623911260100379189771175262951259097844117787546026864298233395018785973407838220794,2967419107278430314271948121839390065537531,1392033864528069307989258628876723954025273850290349124603551945980145172218369096853190103910641114137595210397421162084877056717309,1860289490095528437268047671727065265464386204957551266683205073387165235365917182,4922330097687826035179771933183]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 231213813245246966854602582528139457993960721101275994295311264041389128430130250579614803284979061534061909954508993549122283404752636082602679106031473105766264930232707368211730212604744739947100605888809255353143371723931279601754267134823518898578984562605166488609758279400124827206239371989273629891066838607319872773819278069747642548140538690305417054526264518573628481797851728954725079079349736964993471942936677526294316484940951455505842281975734627391782946505615345986173057539944732612083798233652477448463382279423171865738669059829337644824077821211689613171868469430067957208279391555385308122762009137670417639657940226709034573195092560383001268132663525199380734008963822887462580984656508846017676904873694167664813203167073871354982175820777193759473895171987657261854290241864668272826237455725570204088756725390126869948140059190004220423618596705634294936641295419567117240205983171207973539592894921995379235193434441560850522971314612239450515294345682514552728537405924500287684728530000605473608334738817451282056326774603311523035100650471891041323469711552865365702035047467498934422367872743636006280091928890908871524670186241329546721040488763508952672648463944196325268606268286376508805190568938896872268387095409297903596540094685429357030147728705508229699906171052808539359327755167901447230357632150028584533273310579297406954819989064248155111193551181486551233916291425341219049084348273227794166679842823252662127982499326567166068595337788666882223192604427083441655138765648640749854080102069556035044492442440091099179218466339857886671001537657812570307448884986248342916763431018945318346517255557939986804101410110975226385763503926699335894618614483396534706128851211000917082704183309805601334549737810513379425524650113517005392850798667590719588145599411178467613857514759658740492010027464190957646384903922800808682907894677645614516698942691159837724829669803661433402715329714237130784387880352682484400105768567143545221244890237769927746453725818494768314480227345478117457519064662130087378364278232718100611384119754644452871983904838330454325999463648670115367463217738006975132570077391562879971713855475180074849303989922946867808362032650906565904331614737326625733464992172872238344780052693088314661806967767415938440679867623727619559045715829601601770072266668180268690622570313807697485544435891267139718255831584995899227067814018239403528714403365364937658638849182465320966058387668077748163888884863951064276355424471836988456887752027154307651385248904419649347313889617681960407457416857132689993258636966832424975732985292982050435156681883932772003403402888697922789056362740120360096477390567838684996653574029233861521394321042503288939278372610167861429694752717358242069472626628278133840688874791492106014753406926903729440804621045544599552595161334492684487647935903378561567699564130576201204477610861366283364133048110941773151188219088989650502147540742580628083950897774594158744566382626619159707185198922039646439666337731215366942855298861456651700523966909978222850632009221531425159160839782013961176230235412698597402721299418978122476405201301524367999263593329551650122712357801006546644648067004318725440193)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1392033864528069307989258628876723954025273852777086834627702404515303160906995281597589754923364057487317578587472259150508403569154,1392033864528069307989258628876723954025273851285117088344873480355761183906971847324837329697345456134901423328189514214484637495811,124157295627944212292867841919240177141618430928766418133764890755745648997434540145205874532810223461593100815,24264604741408547612135159996686886344465265178,65442646013431767814490816623134,11449101955738576530501506941979639555620652196383724411769532291421497264870176838670210332397828695135345112267940574614788348414374435,8664553383749368038098163372790141964637244300513685636409198686790600211847865564637461816648164525339963176188490276,20742921002627451836907260381855234369384340323362422293473422462059529422201347827777850775579942635472483088650290665206320,169926008853524085447907547470303217044100811803021133374567506532033173649435569364646786253663825323051506538189958820546064945,37902564646458518500499062519007704428175230717773440812652057830075730481484668301961572025988087033007081428723051131952054992482871,3022383956111874427198803276016072559127421889637457239712860878104759572017088981224078979885333531790673012224251239392850384892480,18217787561524828443994676420856613430785737774498598507356007438456083089704644701360542323011456728527766277404948112900457967093133900,11676239057079879245908465583876297383819769335574338091598849688889833506854717802665680606888582229361837670033506972899601105939444303,66314155801088675528019800076880,21038361724825031624534845909924554143462615617626452786194443472699707901429251492151826020823376857653714915881512375806590720699054339020403286,2967419107278430314271948193896984103465562,570245997723576637192767948727514487852738503825086613396185327599673815593181904401183064009085997432905744400982602141512485,1006909358639745155349771828040445058021848153980324792680280177612455225310073475458637763923615397283233112634158,70296009876373811561078373062871416480837258963947414185343220860085328182903683659238018251812232382589141026777826702128,570245997723573480347871983115184182347457787241330018003910304788991737724948492997980422206326936157971203190977342935774004,570245997723573480347871979834041035680878344927271292995628481394440350613769188970226655381723417707394363302734974765085511,313496019306613475049376759790682896621777102950497361179074549159436055455524760093336576885203310231521159465383534069815308113259115389,93547211823567016050057723370925050792959122977665,313496019306613475049363214148323832447358964655299161224336722656342678395548726554157462763709525674506329572824323073150686663471641476,2568159390237430618229351307363837175715651320511041599877251400476038562186187926288064627971081712967773443841654029468370800675840143242121,172346259244555452396798778735167881792819297555880518114896492636767854150244608376737351758538857984759470361456916904497253254109234521563736421303,4671454717529276617564487111708077494460000310006481161833872303377915017187993434968818588870070348302372972540680244820086731770,69610099755814238225426484477080405289304997966822154423785886375783261082075762834776603089531071930983368981373475992571,4671469012894862447449270406911644005930646894660051504174956796949097115547689634522181916336312263629159416912779776246765695998,69610461762047074629326883457047514558738686210486953841075275538302240304089161926107294462300877940781026490539074237439]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 82951687287972056970569237795825451119624776562461976181485030753239424919475125433688722816379627143495875628384888852218263053520897548351737582507678680924677878420673232962712274912580710334716918142167772691056286336829681847344554953665066397149364826976444767903250329275730337526023846552877139039328838372505770270757305868952338467651300249070340717462913496304331592727415836916761706443310672855275091666510731506877264619751395988569703523442224672491489432201723021966107320609491821355053292047569892820180733838757287482469593284949838189409323442126594340556633209920654322947048601679446550594330296615831662617824201704652759579743036110061836690087757299540170048133586084299930603452378713940989005362760343308214230367492810287996657171291028555041673862781707905503866244005852878461278620719508670116482122159719482982617368654773940167519753923792352817196907872712414855466399842901486685260538650286511140748467191460924179283997160536231974615383484825444927638562405131359157536709717450771967085730503860146858337669229786595599693074197050914701762574469836644598853320600345505795916980665924321376121920864669434365663572225185127215722993939984235767333313139127392978630110016255878066191078187153524849808650513291711780112426798184911342222260242982402062078330424576327045089301237778182774816819466688723534206091327810086297118017502043537935593889570141734025769796873922040724180201580622091499793734194154521619729645554866956098937647684703345826018816604777639594974452638421895468371324373267480063766313003749407003612086296072117318568240921408737910367552600242981207545157392836048148903425914087826932370644284462324230792905156375599195555456344267420518411134189770590502417397330780266669149257272514103200336273875500338279876510861733331521986720779194087110631383846898377097721466769952382117449428554233854831873816348680408847753866148009156725035173135474742225866315252802765653932690450221893224111294718804239713535822540580339727915231279149580712064036875566023066324543007541871819205377872470104236273082843586867882886138143639344478787657252924160609535318862275677034488209102993740118778114078601722745849228017271609031461452865458046718761006736064156989988287801949446244610894974972272545217598156631649763799324104051632739267181295733536147599435893902718901120123713731482358934628718585431430996826560183300656982154144867831976036700157768864998162954709682985321057317664887459673670804020699351392828492586417133728517754842631553156572481476541730765081721181305627682666496603668316353866549479929925938514026497095403748600162375986439995425829312455398710754317479081759160916632424435749875996274128016467171689900300121003708343697803857531823260212358448315166001745170163265641984797560133004861154633238846808670304986717709081092725031486177356602481563778973991959336037715701286936866106169010160508923221955878450266557914574796955413087224575113216720374205002417426267152901)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1013791469160021973709296356245601042620223362266335282067292081472469979916521138519014421414295823292326041728304,36997412984051461460904276283077963,227088439178517759500323677573266941886989454461897036527783044306991036085581,51428172663760266541721488190135592396462133937124992371144014,1860289490758230891230394239100753071832952094949844662063214662417457961144268118,4451598675946265712007151805738636129623,2532094849103926528859740598760091280155459954089405087414619409959894796096494726385335094772114839991790752716220904792,4451598189168435224366953544613548373337,8332330728997297394049438396144139394988888609227673951080356288032833669269501007940172269634031172413068696076006746,2532094848953546391448800910286555080675312192439257411110024077832577625357123050076985850052946210334148556994839164253,538680514662802780617333435434114587635251941342711097821989297073309251711314564829305570567491963657473286806296260514002272,2582558973801134553498449486956315361382961674249518846371529300314183030416034507245689175072200944746753888062414108020,6364974125737375899576852905089355829425413434767716130827287390318119899739510,11403541418213943771048006687758122631375043381574561442861019246675390475624616006498453051819818669235416924044100410052897127383807353,169926008924137408808902326987530139941359251721034622941367526953820159464713953356314502480757851270355566049876327377538233725,315253780981583807800103697138222090012568563751161966904903850238609165268441957652856354681560843953108532141864318,175718278143430004920287550517113151617507889621227658517294191058355600656946426914367227000261453719104624661357380434826290652441836947239652668807,1393930177981573107469214497473479325267338,309093609491399702979665648800758796966605969028438301289569832295832669446464529048360412327936217170073942164092336,309093609491399705167183433075334771606809735197012277434703074478592409748160730178385597578260032356466241701000625,2532094848953546366809420994971740499795985397741403023611692136420903189678143159597789624501927614134147302778432763361,712341153338071278763093726785231765307097335001182911897232274026665840715481282032225728435996915570575342832476221298311516187849874082100497472592918015]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2434054318772385131119810993096270769183120402275096239702854263822663490876159411118794278893188532320208965826825321362525239810447245462699773089428318147653768012360583834766544809868741837898388600267401158121495893175497771123440812159727151348050079637891724157384818070309571457893617577238007325382776175628655900837936009274209871975941970544134199601999719523660711412630241847646984264794578337624134995977253608792227494352379046868007893757219708621724587989056348975193697710896906985242508122685926196095629833461280260955464078065803312822051814958544736096719582711121733314004523316310296718406983053975250155415505299297577797514132009203638419377861991564585828723600483988041471592692735754202063451076046976297898477346278710612784079623834899617814855496430756518316949606946183370509574025091130495681532076011568016745409689968090332304884675048058466283230847835760243577120156864285245362836890736593726913583349880724065209231914611640316931237405988289586892169747213925382689634771413617634745880880237292515449971988657746566525073734559997673902690427428910346523305110783624786133655086317887859239859744097149063848568719694329702382027799017275359514795429514751793691170297983577700425453739673941016027977599533665833806153039889779444381293400681232236296931390595176995918348764225823496256316189136945288866333895484276795166872608342499891131091399303689095904792950394320269364908683908920083178129807950776161319762656778432210670792408245907235169666792772235354503818735545145359293074005128341607403022735794670698535943336277692961007275098823370876661960213142309875812414403062248266882847461329554848283072036620541272415430434341406005807428957927217789590938387728177960524104963832329708842524746796626215186565291685641718542406028876372297464154126745797226645597278624093235786074800374850391955550690704548294556517082987832122261534979901480534704938341911281845212801487355037168574871274225015683975867026666524586436011478735219764434762802151214852038616640275141373101151245434970235589765786334249483160475956663396759564544229894340220550174487461065673052776937752293304187584299399539872694409729704729922739636372796421301789177050322577520230992805594055778961048616492712254435670714176053283791628474959487311198818931194532238603559893838169420677843971750237085476399940896959587265732291025102558844438440706182159193004563613553748740062989180574367408983101793662826864865202016814979471208942763781738682818659131670012242923829684292916256015781481322071894078718367196227281298521023098987217658437163165073816940152197420313100032049207947640438785809597092193482833057788721171095598055752801021504045124885089637029200700121423358891795400852979008961350036516096672516503625391419692287259246616517159257521222665862536605028142300138818682872088927982332188259555802744892026459849659797762517944205650235008343029277252828240975372184121676713000592282157212429254984388588)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [37731153502368127805134966894563145932495376434026017665617203746193403200251457661652546336667996242083250812595]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 180 s19 13824 (Replay.Compact.unpack 180 13824 860408217919767541362099643158965397857177491888035292500059768041593011020464729680448783587585818545561687952297202700736736750399311268650572113929428983144235207310642443714791963041744974630619941670206683647676886525248960909681188081084702072030426608007957672767392884246836282805307202205062615383756007041834258571498040433587879566206521644988568256265034741505945067873910699208134190334455259640502931263894016844391669144106336956894054108484539321012942102283379814414081383055542262840983556259343190038266439107364678357214884932937215982687405673356758265846685819880571753786340777046984948199492488144308913606198774922332514743946024095191464755425611506075872245377852080247185261344151520795182949377474494832917717814862381976649756841296553036783153090549733913323682274557360469520055936019228144453122563869220357842100638476266500286560292352416540020229538956371433364263866404202536425034254690599477879668511376817689006030350818259685)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345759080088293408646887408315470730454957369338609474938978959976 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14003
  rw [show get s20 14003 = 3618503004345759080088293408646887408315470730454957369338609474938978959976 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345759080088293408646887408315470730454957369338609474938978959976)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b26 : f 26 = true)
    (b30 : f 30 = false)
    (b32 : f 32 = false)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b53 : f 53 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b79 : f 79 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b100 : f 100 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345759080088293408646887408315470730454957369338609474938978959976 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345759080088293408646887408315470730454957369338609474938978959976 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=46 ∨ z.val=53 ∨ z.val=60 ∨ z.val=64 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=106 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=152 ∨ z.val=155 ∨ z.val=158 ∨ z.val=173 ∨ z.val=181 ∨ z.val=201 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b23,b26,b30,b32,b33,b49,b51,b53,b61,b65,b67,b76,b77,b79,b86,b90,b100,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    exact eq.mpr (j11.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b30 : plus l z d 30 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 30 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
    exact eq.mpr (j6.mpr trivial)
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b23 b26 b30 b32 b33 b49 b51 b53 b61 b65 b67 b76 b77 b79 b86 b90 b100 b102 b113 b125
