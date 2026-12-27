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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4211067) (leaf 49393565744))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 4243765) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 47781555))) (.fork (.fork (leaf 466329117457) (leaf 66526426882121)) (.fork (leaf 70926889590849) (leaf 85214231748627))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 23 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC false 5 1 (by decide))⟩⟩,⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 123709890961621))) (.fork (.fork (leaf 52615184480) (leaf 131407143526599)) (.fork (leaf 55597677) (leaf 42548682827))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 1228109365533442170262822191216)) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 4210995) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 462973264647)) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 831958574674898568059919335440))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 68727732019293))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 52232641437727) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 4538759) (leaf 434381398715)) (.fork (leaf 53328528777241) (leaf 394513867473))) (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 66526963769369) (leaf 87421576536091))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC false 7 15 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 4391265) (leaf 689))) (.fork (.fork (leaf 113811198713999) (leaf 70926621122665)) (.fork (leaf 124806583574659) (leaf 4588029)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 55794309)) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 66528440279127) (leaf 138005018599635))))) :=
  ⟨⟨⟨(monoC true 20 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 40133852209157)) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (.fork (leaf 52091073) (leaf 34636831121435)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 137997098901563))))) :=
  ⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 28 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 58384713)) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 4391291) (leaf 124807926014083)) (.fork (leaf 50198970428) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 911196409186092210184163819568)) (.fork (leaf 47961801) (leaf 467537224469))) (.fork (.fork (leaf 70926621089857) (leaf 85218258280467)) (.fork (leaf 119310502125765) (leaf 67627146567755))))) :=
  ⟨⟨⟨⟨(monoC false 16 7 (by decide)),(endC h 35 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC false 6 1 (by decide)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 673)) (.fork (leaf 69823350956079) (leaf 4571533))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 44535523155985) (leaf 89618989211651)))) (.fork (.fork (.fork (leaf 4506029) (leaf 96211495673899)) (.fork (leaf 4538837) (leaf 414648984323))) (.fork (.fork (leaf 113812943986823) (leaf 455724622579)) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055))))) :=
  ⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC false 20 40 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 53598585) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147)))) (.fork (.fork (.fork (leaf 4292893) (leaf 4243787)) (.fork (leaf 102815008776219) (leaf 28039358603267))) (.fork (.fork (leaf 4227393) (leaf 4563499)) (.fork (leaf 88520417992845) (leaf 54696447))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 1158785629363652716748094996564)) (.fork (leaf 4325757) (leaf 50419701))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 42145980485) (leaf 767577832769376733023948816406)) (.fork (leaf 435992208065) (leaf 53330676293657))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 4407727) (leaf 56367819))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC false 19 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 140204578889951)))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 70927023808577)) (.fork (leaf 50976825) (leaf 1124119076801887445821395845190))) (.fork (.fork (leaf 15976165094388424707) (leaf 128108608430249)) (.fork (leaf 43756789853) (leaf 67624059232283))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC false 22 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53926305) (leaf 400822870753)) (.fork (leaf 139104664330421) (leaf 52228882915343))) (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)))) (.fork (.fork (.fork (leaf 450892194535) (leaf 137996964618299)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4292987))))) :=
  ⟨⟨⟨⟨(monoC true 7 2 (by decide)),(incC false 11 23 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 4342109) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4407791)) (.fork (leaf 57056031) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 136901614280873))))) :=
  ⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 49108821) (leaf 44535523156041))) (.fork (.fork (leaf 4440533) (leaf 4587973)) (.fork (leaf 118208171532423) (leaf 55614063)))) (.fork (.fork (.fork (leaf 53565813) (leaf 52232238784587)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(monoC false 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56548065) (leaf 792339658304644129070137147440)) (.fork (leaf 54663675) (leaf 4276601))) (.fork (.fork (leaf 58384665) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (.fork (leaf 51407077454) (leaf 42334217707533)) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53205321) (leaf 53330676293661)) (.fork (leaf 4358513) (leaf 822053845287203943693542834188))))) :=
  ⟨⟨⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 4210971)) (.fork (leaf 4227437) (leaf 16516610251866202171))) (.fork (.fork (leaf 461496689413) (leaf 42686259806)) (.fork (leaf 70927023349823) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 4391295))) (.fork (.fork (leaf 4276505) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 57662313))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 34636696870935))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 411561599739)) (.fork (leaf 50601672770) (leaf 53332689936415))) (.fork (.fork (leaf 4972718) (leaf 53330676293663)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189)))) (.fork (.fork (.fork (leaf 131403384741935) (leaf 66526426865689)) (.fork (leaf 35737416622125) (leaf 51353703))) (.fork (.fork (leaf 85218258542619) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC false 18 36 8 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC false 24 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 113809185431687))) (.fork (.fork (leaf 443643552467) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (.fork (leaf 96214716899371) (leaf 693292364427837485998026178580)) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 4432411) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 47111585806)) (.fork (leaf 4325697) (leaf 129207986053219))) (.fork (.fork (leaf 137997098901619) (leaf 4309329)) (.fork (leaf 58384693) (leaf 4588027))))) :=
  ⟨⟨⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 48929945346057) (leaf 52212482138))) (.fork (.fork (leaf 95117218521101) (leaf 631)) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 4227405) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 70927023611969))) (.fork (.fork (leaf 85214097530891) (leaf 132506789388457)) (.fork (leaf 458543538941) (leaf 655)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 53959077)) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 861672762837928402911926845516) (leaf 583)) (.fork (leaf 101716972740661) (leaf 4210975))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56908557) (leaf 133605897822307)) (.fork (leaf 123709085196433) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 4276533) (leaf 138003407855771))))) :=
  ⟨⟨⟨⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 6425)) (.fork (leaf 4342047) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 70926889525345) (leaf 16079778123998781467)))) (.fork (.fork (.fork (leaf 458812007165) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759))) (.fork (.fork (leaf 4440461) (leaf 141302345244833)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(limitC h false)⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 100615985488007))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 437603017411)))) (.fork (.fork (.fork (leaf 397601252055) (leaf 4342093)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 123709622493385) (leaf 51129237069845)) (.fork (leaf 69826572574767) (leaf 16516663028425121947))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC false 9 18 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56531679) (leaf 4309265)) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 114912858284177)) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 51138609226)) (.fork (leaf 55401045) (leaf 615))) (.fork (.fork (leaf 4571527) (leaf 35736342732817)) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))))) :=
  ⟨⟨⟨⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 122606352326811)) (.fork (leaf 102814739554331) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 5014110) (leaf 96217938911367)))) (.fork (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 50796579)) (.fork (leaf 54494462076) (leaf 457066963705))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 9 (by decide)),(monoC false 21 9 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 66528440279095) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 114909770817677) (leaf 54876693))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 4440531) (leaf 70926889607285)) (.fork (leaf 124808194449539) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 965653078595662189055595044870) (leaf 52822711))) (.fork (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 66526426865737))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 85216110796811)) (.fork (leaf 128106595147973) (leaf 67627146567723))) (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 4260193)))) (.fork (.fork (.fork (leaf 45501833335) (leaf 87420906365063)) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 58006419) (leaf 107211175518211)) (.fork (leaf 4440573) (leaf 53554823278))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 54 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 35737953542169) (leaf 140202833862815))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 425253479199) (leaf 4325661)) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4588001) (leaf 58384685))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC false 27 54 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)) (.fork (leaf 18143619768329) (leaf 51944013910))) (.fork (.fork (leaf 629) (leaf 4210999)) (.fork (leaf 110512261111943) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 123709622509769)) (.fork (leaf 4342043) (leaf 16228362279233740827))) (.fork (.fork (leaf 138004616012003) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 70927023743073) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 55958169)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 861672762837928402911926845468)) (.fork (leaf 4596271) (leaf 47601309))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC false 4 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 30238650343447) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 49930502200) (leaf 4555235)) (.fork (leaf 4571537) (leaf 452368769771))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 27 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 70926889394241)) (.fork (leaf 419212944143) (leaf 85218258313243))) (.fork (.fork (leaf 67627280851043) (leaf 15935627749403353115)) (.fork (leaf 132506789159081) (leaf 56138415)))) (.fork (.fork (.fork (leaf 671) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 473980461859))) (.fork (.fork (leaf 4440493) (leaf 118209782210711)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC false 23 46 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 67626341195803)) (.fork (leaf 1267728283084220674327277207680) (leaf 89620063739907)))) (.fork (.fork (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 87421577486363) (leaf 463241732871)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))) :=
  ⟨⟨⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 132505178595473) (leaf 4301323))) (.fork (.fork (leaf 49682331) (leaf 58384669)) (.fork (leaf 4309293) (leaf 4268551)))) (.fork (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 24740957888517) (leaf 41877512257)) (.fork (leaf 110510650499207) (leaf 435857973953))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 15 7 (by decide)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 4391281)) (.fork (leaf 122606218076311) (leaf 57269049))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 35737416605713)) (.fork (leaf 51533949) (leaf 4243739)))) (.fork (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 113811198828687))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC false 25 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 96218744414255) (leaf 70927023808625)) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 440690401997) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 4538755) (leaf 52228882915351)) (.fork (leaf 47415999) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 48185458718)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(incC false 3 6 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 452771472107))) (.fork (.fork (leaf 69825498701855) (leaf 53002939)) (.fork (leaf 88521357615255) (leaf 467805692693)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 26941189365777)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 138001260044443)) (.fork (leaf 4342113) (leaf 681))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (.fork (leaf 53746059) (leaf 69827109511255)) (.fork (leaf 399212061403) (leaf 68725987057741))) (.fork (.fork (leaf 4555265) (leaf 99513654485043)) (.fork (leaf 4440451) (leaf 16223910910703919227))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(incC false 10 20 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (.fork (leaf 114909770817679) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 53401953)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))))) :=
  ⟨⟨⟨⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 757673105447744466510940487698)) (.fork (leaf 80823165411331) (leaf 51714195))) (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 56498907)))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 405521064685)) (.fork (leaf 478410187567) (leaf 37933755179011))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 747768376060085868192602603534) (leaf 70926889590897))) (.fork (.fork (leaf 85216110813211) (leaf 4407751)) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322573365) (.fork (leaf 39192829977) (leaf 134702322065461))) (.fork (.fork (leaf 91818415939715) (leaf 4587979)) (.fork (leaf 466194883345) (leaf 48990863402)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 70925010083873) (leaf 470624609051))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 4276531)) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759)))) (.fork (.fork (.fork (leaf 4456929) (leaf 132506252353743)) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 95119232573485) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 886434585716887172541300916262))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 55417431) (leaf 69825364353055))) (.fork (.fork (leaf 41743278143) (leaf 1178595087880760525202285363292)) (.fork (leaf 53188935) (leaf 4334095)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 87421577519247)) (.fork (leaf 57252663) (leaf 141304224751857))) (.fork (.fork (leaf 120406925860891) (leaf 901291679798411096616602468428)) (.fork (leaf 16512123694669062235) (leaf 56335047))))) :=
  ⟨⟨⟨⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 4456911) (leaf 403910255337))) (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 54628696190)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 472235418401)) (.fork (leaf 51132995575837) (leaf 38521659407))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654517813) (.fork (leaf 4505987) (leaf 4407707))) (.fork (.fork (leaf 54893079) (leaf 132506252353681)) (.fork (leaf 137997233119339) (leaf 58384719)))) (.fork (.fork (.fork (leaf 4506027) (leaf 140204578791547)) (.fork (leaf 70926889607277) (leaf 124808731320451))) (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 141304358969585))) (.fork (.fork (leaf 70926084087873) (leaf 119311039013063)) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4465183)) (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 4555249)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 4342045)) (.fork (leaf 16476112489837125755) (leaf 4489709))) (.fork (.fork (leaf 102814740275227) (leaf 56695539)) (.fork (leaf 29139004497941) (leaf 4292929))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 58384687))) (.fork (.fork (leaf 4555259) (leaf 4391293)) (.fork (leaf 42280214599) (leaf 4440541)))) (.fork (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 53332555735117) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 124801482776643))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343))) (.fork (.fork (leaf 478275953455) (leaf 7147429601283)) (.fork (leaf 135804653068487) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 85214097530899) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 43891023967))) (.fork (.fork (leaf 67623924949019) (leaf 441898509007)) (.fork (leaf 57809787) (leaf 39058595863))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 52451565)) (.fork (leaf 708149458509379421723259224078) (leaf 466060649233))) (.fork (.fork (leaf 47830836387863) (leaf 48722395174)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 139105067032699) (leaf 119311441764563)) (.fork (leaf 4358523) (leaf 124807791796355))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 4588003) (leaf 55237185))) (.fork (.fork (leaf 53332690001999) (leaf 139103322218709)) (.fork (leaf 109411541508227) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 131403384938543) (leaf 66526963769429))) (.fork (.fork (leaf 70926621089889) (leaf 85216110796819)) (.fork (leaf 114912455614661) (leaf 56154801))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 443375084243) (leaf 70926621139061))) (.fork (.fork (leaf 62127843434573) (leaf 4489633)) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 4522453)) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 66524279136309)) (.fork (leaf 4489713) (leaf 97318390276241))))) :=
  ⟨⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 4374835) (leaf 107212249784323))) (.fork (.fork (leaf 4243741) (leaf 61029808201775)) (.fork (leaf 1218209169838954549289179250796) (leaf 127008827564131)))) (.fork (.fork (.fork (leaf 46574649350) (leaf 4440571)) (.fork (leaf 4358445) (leaf 4260199))) (.fork (.fork (leaf 51675545682) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 48338679)) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (.fork (leaf 62126769446957) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 4538831)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 96211495673871))) (.fork (.fork (leaf 70927023808609) (leaf 457335431929)) (.fork (leaf 649) (leaf 139104664461493))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 577) (leaf 99509359386645)) (.fork (leaf 4563499) (leaf 52271319))) (.fork (.fork (leaf 56875785) (leaf 48319692832)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 125908377215173) (leaf 35736342732825))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (missingC h 15 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 128107668906183) (leaf 4366867))) (.fork (.fork (leaf 46173003905) (leaf 113810124972175)) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 643) (leaf 66524279119897))) (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 69827109511223) (leaf 138005287166179))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57629541) (leaf 53332555702301)) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 29139004465157)) (.fork (leaf 47380054034) (leaf 4374849)))) (.fork (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)) (.fork (leaf 18143619751945) (leaf 62129454243913))))) :=
  ⟨⟨⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 52480950366) (leaf 633)) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 4489631)) (.fork (leaf 57432909) (leaf 99517815234611)))) (.fork (.fork (.fork (leaf 89619258433539) (leaf 51129505521691)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400))))) :=
  ⟨⟨⟨⟨(carry (missingC h 46 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 127005338427527) (leaf 7129))) (.fork (.fork (leaf 53332287348761) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 16079760531812474907)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 871577492225609516479219892256) (leaf 657))) (.fork (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796)) (.fork (leaf 53975463) (leaf 473711993635))))) :=
  ⟨⟨⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 103916265447477) (leaf 4243805)) (.fork (leaf 585) (leaf 4227381))) (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 52631811) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 95115071037483) (leaf 140204577906811))) (.fork (.fork (leaf 50042823) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 11 (by decide)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4211067) (leaf 49393565744))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 4243765) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 47781555))) (.fork (.fork (leaf 466329117457) (leaf 66526426882121)) (.fork (leaf 70926889590849) (leaf 85214231748627))))) (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 442166977231) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 123709890961621))) (.fork (.fork (leaf 52615184480) (leaf 131407143526599)) (.fork (leaf 55597677) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 1228109365533442170262822191216)) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 4210995) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 462973264647)) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 831958574674898568059919335440))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 68727732019293))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 52232641437727) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 4538759) (leaf 434381398715)) (.fork (leaf 53328528777241) (leaf 394513867473))) (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 66526963769369) (leaf 87421576536091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 4391265) (leaf 689))) (.fork (.fork (leaf 113811198713999) (leaf 70926621122665)) (.fork (leaf 124806583574659) (leaf 4588029)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 55794309)) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 440421933773)) (.fork (leaf 66528440279127) (leaf 138005018599635))))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 40133852209157)) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (.fork (leaf 52091073) (leaf 34636831121435)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (.fork (leaf 56728311) (leaf 46732801187861)) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 123709085524113) (leaf 137997098901563)))))) (.fork (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 58384713)) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 4391291) (leaf 124807926014083)) (.fork (leaf 50198970428) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 911196409186092210184163819568)) (.fork (leaf 47961801) (leaf 467537224469))) (.fork (.fork (leaf 70926621089857) (leaf 85218258280467)) (.fork (leaf 119310502125765) (leaf 67627146567755))))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 673)) (.fork (leaf 69823350956079) (leaf 4571533))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 44535523155985) (leaf 89618989211651)))) (.fork (.fork (.fork (leaf 4506029) (leaf 96211495673899)) (.fork (leaf 4538837) (leaf 414648984323))) (.fork (.fork (leaf 113812943986823) (leaf 455724622579)) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 53598585) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147)))) (.fork (.fork (.fork (leaf 4292893) (leaf 4243787)) (.fork (leaf 102815008776219) (leaf 28039358603267))) (.fork (.fork (leaf 4227393) (leaf 4563499)) (.fork (leaf 88520417992845) (leaf 54696447))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 1158785629363652716748094996564)) (.fork (leaf 4325757) (leaf 50419701))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 42145980485) (leaf 767577832769376733023948816406)) (.fork (leaf 435992208065) (leaf 53330676293657))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 4407727) (leaf 56367819)))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 140204578889951)))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 70927023808577)) (.fork (leaf 50976825) (leaf 1124119076801887445821395845190))) (.fork (.fork (leaf 15976165094388424707) (leaf 128108608430249)) (.fork (leaf 43756789853) (leaf 67624059232283))))) (.fork (.fork (.fork (.fork (leaf 53926305) (leaf 400822870753)) (.fork (leaf 139104664330421) (leaf 52228882915343))) (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)))) (.fork (.fork (.fork (leaf 450892194535) (leaf 137996964618299)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 4342109) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4407791)) (.fork (leaf 57056031) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 136901614280873))))) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 49108821) (leaf 44535523156041))) (.fork (.fork (leaf 4440533) (leaf 4587973)) (.fork (leaf 118208171532423) (leaf 55614063)))) (.fork (.fork (.fork (leaf 53565813) (leaf 52232238784587)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)))))) (.fork (.fork (.fork (.fork (.fork (leaf 56548065) (leaf 792339658304644129070137147440)) (.fork (leaf 54663675) (leaf 4276601))) (.fork (.fork (leaf 58384665) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (.fork (leaf 51407077454) (leaf 42334217707533)) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53205321) (leaf 53330676293661)) (.fork (leaf 4358513) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 4210971)) (.fork (leaf 4227437) (leaf 16516610251866202171))) (.fork (.fork (leaf 461496689413) (leaf 42686259806)) (.fork (leaf 70927023349823) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 4391295))) (.fork (.fork (leaf 4276505) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 57662313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 34636696870935))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 411561599739)) (.fork (leaf 50601672770) (leaf 53332689936415))) (.fork (.fork (leaf 4972718) (leaf 53330676293663)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189)))) (.fork (.fork (.fork (leaf 131403384741935) (leaf 66526426865689)) (.fork (leaf 35737416622125) (leaf 51353703))) (.fork (.fork (leaf 85218258542619) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 113809185431687))) (.fork (.fork (leaf 443643552467) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (.fork (leaf 96214716899371) (leaf 693292364427837485998026178580)) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) (.fork (.fork (.fork (.fork (leaf 57613155) (leaf 132503030833297)) (.fork (leaf 4432411) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 47111585806)) (.fork (leaf 4325697) (leaf 129207986053219))) (.fork (.fork (leaf 137997098901619) (leaf 4309329)) (.fork (leaf 58384693) (leaf 4588027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 48929945346057) (leaf 52212482138))) (.fork (.fork (leaf 95117218521101) (leaf 631)) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 4227405) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 105015642808479)) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 70927023611969))) (.fork (.fork (leaf 85214097530891) (leaf 132506789388457)) (.fork (leaf 458543538941) (leaf 655)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 53959077)) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 861672762837928402911926845516) (leaf 583)) (.fork (leaf 101716972740661) (leaf 4210975)))))) (.fork (.fork (.fork (.fork (.fork (leaf 56908557) (leaf 133605897822307)) (.fork (leaf 123709085196433) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 4276533) (leaf 138003407855771))))) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 6425)) (.fork (leaf 4342047) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 70926889525345) (leaf 16079778123998781467)))) (.fork (.fork (.fork (leaf 458812007165) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 35738356211759))) (.fork (.fork (leaf 4440461) (leaf 141302345244833)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 100615985488007))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 35737953558581) (leaf 437603017411)))) (.fork (.fork (.fork (leaf 397601252055) (leaf 4342093)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 123709622493385) (leaf 51129237069845)) (.fork (leaf 69826572574767) (leaf 16516663028425121947))))) (.fork (.fork (.fork (.fork (leaf 56531679) (leaf 4309265)) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 114912858284177)) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 51138609226)) (.fork (leaf 55401045) (leaf 615))) (.fork (.fork (leaf 4571527) (leaf 35736342732817)) (.fork (leaf 4309361) (leaf 822053845287203943693542785036)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 122606352326811)) (.fork (leaf 102814739554331) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 5014110) (leaf 96217938911367)))) (.fork (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 50796579)) (.fork (leaf 54494462076) (leaf 457066963705))))) (.fork (.fork (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 66528440279095) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 114909770817677) (leaf 54876693))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 4440531) (leaf 70926889607285)) (.fork (leaf 124808194449539) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 965653078595662189055595044870) (leaf 52822711))) (.fork (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 66526426865737))))) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 85216110796811)) (.fork (leaf 128106595147973) (leaf 67627146567723))) (.fork (.fork (leaf 16408510665058967587) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 4260193)))) (.fork (.fork (.fork (leaf 45501833335) (leaf 87420906365063)) (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 58006419) (leaf 107211175518211)) (.fork (leaf 4440573) (leaf 53554823278)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 35737953542169) (leaf 140202833862815))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 425253479199) (leaf 4325661)) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 4588001) (leaf 58384685))))) (.fork (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 4358525)) (.fork (leaf 18143619768329) (leaf 51944013910))) (.fork (.fork (leaf 629) (leaf 4210999)) (.fork (leaf 110512261111943) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 123709622509769)) (.fork (leaf 4342043) (leaf 16228362279233740827))) (.fork (.fork (leaf 138004616012003) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 70927023743073) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 55958169)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 861672762837928402911926845468)) (.fork (leaf 4596271) (leaf 47601309))))) (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 30238650343447) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 49930502200) (leaf 4555235)) (.fork (leaf 4571537) (leaf 452368769771)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 70926889394241)) (.fork (leaf 419212944143) (leaf 85218258313243))) (.fork (.fork (leaf 67627280851043) (leaf 15935627749403353115)) (.fork (leaf 132506789159081) (leaf 56138415)))) (.fork (.fork (.fork (leaf 671) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 473980461859))) (.fork (.fork (leaf 4440493) (leaf 118209782210711)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))))) (.fork (.fork (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (leaf 4456945))) (.fork (.fork (leaf 470758843163) (leaf 67626341195803)) (.fork (leaf 1267728283084220674327277207680) (leaf 89620063739907)))) (.fork (.fork (.fork (leaf 4227357) (leaf 1129071441495734758279361364040)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 87421577486363) (leaf 463241732871)) (.fork (leaf 792339655980340863884071403552) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 132505178595473) (leaf 4301323))) (.fork (.fork (leaf 49682331) (leaf 58384669)) (.fork (leaf 4309293) (leaf 4268551)))) (.fork (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 24740957888517) (leaf 41877512257)) (.fork (leaf 110510650499207) (leaf 435857973953))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 4391281)) (.fork (leaf 122606218076311) (leaf 57269049))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 35737416605713)) (.fork (leaf 51533949) (leaf 4243739)))) (.fork (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 113811198828687))) (.fork (.fork (leaf 54335955) (leaf 62128917192781)) (.fork (leaf 96218610196615) (leaf 476799378221)))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218744414255) (leaf 70927023808625)) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 440690401997) (leaf 472369652513)) (.fork (leaf 68725718491165) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 4538755) (leaf 52228882915351)) (.fork (leaf 47415999) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 48185458718)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))))) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 452771472107))) (.fork (.fork (leaf 69825498701855) (leaf 53002939)) (.fork (leaf 88521357615255) (leaf 467805692693)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 26941189365777)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 138001260044443)) (.fork (leaf 4342113) (leaf 681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (.fork (leaf 53746059) (leaf 69827109511255)) (.fork (leaf 399212061403) (leaf 68725987057741))) (.fork (.fork (leaf 4555265) (leaf 99513654485043)) (.fork (leaf 4440451) (leaf 16223910910703919227))))) (.fork (.fork (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (.fork (leaf 114909770817679) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 103915459813421)))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 53401953)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 757673105447744466510940487698)) (.fork (leaf 80823165411331) (leaf 51714195))) (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 56498907)))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 405521064685)) (.fork (leaf 478410187567) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 747768376060085868192602603534) (leaf 70926889590897))) (.fork (.fork (leaf 85216110813211) (leaf 4407751)) (.fork (leaf 16084264681195659291) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 1030033819615609698666218192928) (leaf 57826173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573365) (.fork (leaf 39192829977) (leaf 134702322065461))) (.fork (.fork (leaf 91818415939715) (leaf 4587979)) (.fork (leaf 466194883345) (leaf 48990863402)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 70925010083873) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 4276531)) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759)))) (.fork (.fork (.fork (leaf 4456929) (leaf 132506252353743)) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 95119232573485) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 886434585716887172541300916262)))))) (.fork (.fork (.fork (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 55417431) (leaf 69825364353055))) (.fork (.fork (leaf 41743278143) (leaf 1178595087880760525202285363292)) (.fork (leaf 53188935) (leaf 4334095)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 87421577519247)) (.fork (leaf 57252663) (leaf 141304224751857))) (.fork (.fork (leaf 120406925860891) (leaf 901291679798411096616602468428)) (.fork (leaf 16512123694669062235) (leaf 56335047))))) (.fork (.fork (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 4456911) (leaf 403910255337))) (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 54628696190)))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 472235418401)) (.fork (leaf 51132995575837) (leaf 38521659407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99513654517813) (.fork (leaf 4505987) (leaf 4407707))) (.fork (.fork (leaf 54893079) (leaf 132506252353681)) (.fork (leaf 137997233119339) (leaf 58384719)))) (.fork (.fork (.fork (leaf 4506027) (leaf 140204578791547)) (.fork (leaf 70926889607277) (leaf 124808731320451))) (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 141304358969585))) (.fork (.fork (leaf 70926084087873) (leaf 119311039013063)) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4465183)) (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 4555249)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 4342045)) (.fork (leaf 16476112489837125755) (leaf 4489709))) (.fork (.fork (leaf 102814740275227) (leaf 56695539)) (.fork (leaf 29139004497941) (leaf 4292929))))) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 58384687))) (.fork (.fork (leaf 4555259) (leaf 4391293)) (.fork (leaf 42280214599) (leaf 4440541)))) (.fork (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 53332555735117) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4374811) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 124801482776643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343))) (.fork (.fork (leaf 478275953455) (leaf 7147429601283)) (.fork (leaf 135804653068487) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 85214097530899) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 43891023967))) (.fork (.fork (leaf 67623924949019) (leaf 441898509007)) (.fork (leaf 57809787) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 52451565)) (.fork (leaf 708149458509379421723259224078) (leaf 466060649233))) (.fork (.fork (leaf 47830836387863) (leaf 48722395174)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 451026428647) (leaf 137996964552763)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 139105067032699) (leaf 119311441764563)) (.fork (leaf 4358523) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 4588003) (leaf 55237185))) (.fork (.fork (leaf 53332690001999) (leaf 139103322218709)) (.fork (leaf 109411541508227) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 131403384938543) (leaf 66526963769429))) (.fork (.fork (leaf 70926621089889) (leaf 85216110796819)) (.fork (leaf 114912455614661) (leaf 56154801))))) (.fork (.fork (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 443375084243) (leaf 70926621139061))) (.fork (.fork (leaf 62127843434573) (leaf 4489633)) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 4522453)) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 66524279136309)) (.fork (leaf 4489713) (leaf 97318390276241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 4374835) (leaf 107212249784323))) (.fork (.fork (leaf 4243741) (leaf 61029808201775)) (.fork (leaf 1218209169838954549289179250796) (leaf 127008827564131)))) (.fork (.fork (.fork (leaf 46574649350) (leaf 4440571)) (.fork (leaf 4358445) (leaf 4260199))) (.fork (.fork (leaf 51675545682) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 48338679)) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (.fork (leaf 62126769446957) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 4538831)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 96211495673871))) (.fork (.fork (leaf 70927023808609) (leaf 457335431929)) (.fork (leaf 649) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 99509359386645)) (.fork (leaf 4563499) (leaf 52271319))) (.fork (.fork (leaf 56875785) (leaf 48319692832)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 125908377215173) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 62125695688749)) (.fork (leaf 128107668906183) (leaf 4366867))) (.fork (.fork (leaf 46173003905) (leaf 113810124972175)) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 643) (leaf 66524279119897))) (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 69827109511223) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57629541) (leaf 53332555702301)) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 29139004465157)) (.fork (leaf 47380054034) (leaf 4374849)))) (.fork (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)) (.fork (leaf 18143619751945) (leaf 62129454243913))))) (.fork (.fork (.fork (.fork (leaf 52480950366) (leaf 633)) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 4489631)) (.fork (leaf 57432909) (leaf 99517815234611)))) (.fork (.fork (.fork (leaf 89619258433539) (leaf 51129505521691)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)))))) (.fork (.fork (.fork (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 127005338427527) (leaf 7129))) (.fork (.fork (leaf 53332287348761) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 16079760531812474907)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 871577492225609516479219892256) (leaf 657))) (.fork (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796)) (.fork (leaf 53975463) (leaf 473711993635))))) (.fork (.fork (.fork (.fork (leaf 103916265447477) (leaf 4243805)) (.fork (leaf 585) (leaf 4227381))) (.fork (.fork (leaf 138003542139035) (leaf 109410601984131)) (.fork (leaf 52631811) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 95115071037483) (leaf 140204577906811))) (.fork (.fork (leaf 50042823) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [207654915,118368613908542942973962,984185451737702101558333462,120139825651574157971480,984185451792022408108281882,120139825651606370488348,212692057483930019773614647058216423460,868114404279976009485094954,15575365796859972,35850991769249508761496364968252053112590431,127596536662731886692,64095750325580225478420028559464,3961659608259595000986059673706,64313627772494452406802274422891,14383355602767984,293746265202859569573375586368476692234205499517,127596536630518583428,8451416384296620163173814407,125899884663929966729,8448998237509485725471576202,2520761214370643857659362973193361171401255171199135,8451416384296690531917992097,4586521565243456971681755225444324577473,35851022341493411814561441755814439560515785,212692057335377215059296949878408515788,126803903128046244054,8212023098997335974059544799,8151540208397254207411687648,3822993396831870252159535780065,3922040688347417082706274947298,4476647504438383016675815592163,36775956708,38386766053,38923702502,40534511847,41071448296,43219194089,49125495018,51273240811,51810177260,52884050157,53420986606,53957923055,54494859504,55568732401,56105668850,56642605299,57179541748,58253414645,59327287542,59864223991,60401160440,62548906233,64159715578,64696652027,66307461372,66844397821,68992143614,170744811775,64987767122505551956998258528512,65205646987271418114638853804289,1901354979586,1907260625155,69233787912823995730330083496215,127989809984170758425,70363060031578063471875343061283,15624128417435955,15575371702440244,1038482444534174224814391,8507328170868614942659023186,125935917858995442013,4647530085390916138509706900419436974463,303476245283290184458277252,64095780549316011654508101865861,35966588746435643856104636097036085297779084,4331965884557097181132435040062700360079,2414432684999603164378172125193110536571791408730523,1761687081372,65232436786385990002377797505441,146312696227,125911208356,150605435301,145238757798,147384996263,64095819234942239322641692463528,54766539178,281811264703101614960239757234191733163,329669071140211767414142190870798504366,133426352559,114098213296,121467850038112489905,35846829956394706189898303148346315353723316,118260847290719539638,121467608145554379196,66777441649381148105758617735626,117432083801528930763,281815159004974888406578956432414347724,281815159004974887521045105129060307406,64908623165520406446452809338982863,2406394425977938345304257532861988193926823144427988,19712978162006635265598199642408829080156391372513972693,121503834853592469975,6426313321473738122332458272758081219258473673261608840597910446441202488349163,93346689074581447749834166059787982332228451726870744830183799234138623]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 227764669481945594925133855888213937795081681072450643602752631383471390326945168731480686143742335614467968161916654372987397111152087506159525239492242573646297235579107448080567124997619142442288537104448486030465722113634816553728787246227465336933178111834100760771704078027174228757279266205288110480842202335584291606071978185593352863513825870149674133099854285922301328627706147720570474207740677217640371285876096378860600335849943492397020724367693892096255516820513061684977372434400387644537126569532710174119094190506673083216484692112378487351890365326990157636836361071759618256841992855251512641322371882427044422527203061819061507335530707484135707674726121147474081481835472637975240428126367662986543108568681721337652716023011383553943994106762440349592852266982226168424770029326180393111289363340253430260883389945935338464432965778988544964540430059610797251832487912102050552516359246056724814574094757882965737342162438475605549561789020019071168487396560475321422978779749057827399691603026629176368956641568573190786088028413239356094412641678692362935345595964225109488504614550166329761346111699659677366973761521621767606371601122153161362208407416835980634868063575279329830637242732587369363162673205868308964718226129218836859703695346463803377756377417965676263191582534869247290596179945373904059601402755032716831269582317560630723162642597912942569151470619865395439686971513159683800372400590260553398184190997945012073792852680900102265291534752203403647759208386853709300653160261904238966536689794760236854749469058620217582060122179670764408479688757550535306570948076778770919355262182536899234432587698555814250885671850769729056116590892325415965594740233056098899613737415207284599613532668976949030981247658611822275012064765582524857704195799414308364074550619011845283783155304941226035948268081624951691262112310743612028388419134228347173689749993454020752843384067878954877492347317603816328149247133844385742204126903185845970074407793300101412742051391286395024273751955623167349291352840545686714802197859475181714205848017521863344503764898345328134664674734994112495061163842954332803542973591590270918010850399144272595362856443709081012876535432815059585244777862468128017573552504197799859122955592793875171542239476386749583141346756553748934682689984312621079782285647994300382294105077649452311609608132110550627129293605440348441255084495508997701054965058214665985578471597692496237978311874903020903527589912455281808103034159234690290188516359958164412846936101504630634277700406976113582356667759322167342503747580365695922754064071823578945763428278043985950806035969453718164172925360575857784937064144583587989823385361906969176380581829035127623977675512894264583498846768531935711655196847965003868935256425270145229280316265436182757817270666105169102764594607389678277918506921099573179339287086946394225750479750699294386097602852933341167241469723815744532068960901694449869278179171250654773976043600168396137363235677453328089415292367792096084454542173478089419850396249241892129132775230522869566546132938763268879329657248619263891408216807083076143877300206826550063716274377465114836338430)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [244597424051107799771622916636940866138,252573684006177816238196290913606439534,293746265202859569573375581646110209364560286321,300707184747099823988638490391571450239865950856,8153984033592630577723019915,8560440773122258826367439504,4646865466015383120349840967733432128167,106551312390378294973147,281815158975264327168581929053797487343,148461097712,150606222116,7131756999107577859856012806041522538405121602600067416879848450869895616589373258899428131844971751368224201838233228239,1840079803344,8315993375545137908655854548,959924146214113622600291286,4448938759650918605061039324746987181019,4463560267604552679662981202410070971356,3644632100508856551023087981533,300617981766305701496068705688478848759323792363,328339924373105307060460657119346496492,89162127092199144606650601701643293897115918668783,110477677168926462961,8482855539588811134073934836,15324652449207285,1797660382200,1803565962233,15320253865825274,37808897559263344393583656522290174,127593343831310701567]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7711538098540204124484347236588643876355623634864786955683276571390100154346111169714191481739658260996386796622816836023699831240454671180394438922512810729368009425841899798335133474514890233687590167043197042751818984036865546378094039789079025405989149628600667874997097026362422531209722842568522587664231989252310786084036631984366826384827782440557462663212154349648948664467308420925598878475192077140198648707433945916179874536550965708012168056612805281582495674645122652275631496757953146029097207251615502026426356426253232646912553419371743091239574966111510072842542387977736592388500545032413494495304715169242009990821136859388369500040078375674023209484024981284149566209478970074139667575190201008562775898550745675928714951599036749139231514296678994875257687802135904975159222968101370903114627918108066877893802177044488158510059973183780010263330879915910791295758758215783594055073647694845933670975706468227530172634306280712650336553637570653411734641218772315041693367917410135663789674824159520030267402308242581512723480060502200517502462203559957909112844612056911732240006022989510836889939683942551571952672264768828910261920121515787876841895802256083340228825797844756531301274797390064383990437456480636498777125414500772487940122740937416280406101381109971719443274938793206184212328944786312584856026185899438849474969382326117210694055869708099881831925867616396111352938490954743814996710605148782264318531365715962940441850149271340508069432908069445075916975269433592648430248023198157603867948375158893640406717368113544243113657956117095924033223204257161498384154668337274278013816712961018383517657875480454709726026725518845313600683004789413269698716388508131487863649531671981583041118449971653461686010676043321926598072132622779814978887963888209645778799513362585831955433736761096762158379002254577624151879697276575991101689724206617673657907988314415413929741875958067475839079013186530602472876032716462046114370231154355022500078855999317186493571754468704547969399310508748880277904380508604007934471113451636892246691631127771831118486754625662709429636276091591795822694413411429439840879241364876799269796137205982496743514326182971222546561101880108455968414526676975698365713590796899609315993340226112000466408560230470623220379343813197123275686999635583665906847282682426620635890359459825542272727513325748268650055535320618121593562883695350318462177403322555040455047249326458965464684420840730027503860682454243999995877355266734561719168805150159698475217350589183690271368538128595101535906677013948463006341773466121942086753639646985969215301866127695384462906527360207734188316549375129322826537262877919052814085162400508545579785171178600839498082109807925710349866743602462726382446524534467185488553726320735240866753021885)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [145237709829,311057201673539447808240220712296158222,148997968911,8451412842539906549867877394,1846523040787,121503641340619854870,1834710438935,15223485031093280,14682447462110243,337644682622688423273093138116352283684,121467801659600868389,15421421283808295,148459787309,123125328636371276846,15131114779874355,119089606531404502070,126764729727234610231,4721985020816235739213540194724495856705,88066000847858773580431274631656733483131696583746,3268289863133344097525284803651,70581075010332554258768285504583,567179788214572678761046820105851990,4615343940339763719919879951447,148995609691,122688935004,123954087878666982495,15025548778312800,5070913132336882697309108835432,148458738814,14928779943711873,122296565148254540930,127161046494980150414,1051739115552189626389647,8398524109233535368553403537,8345329897430965788102202514,126372767029025150099,8371927150906203168004215956,36696546928068188371147299234472887305999510,4692738435204877347167925724912043529372,128386126751916299433,8451413137669663190292731052,38944454999495923014058473184826545,121503834854666343603,126764681347112178868,123918058929422537910,8451413137669733559036908727,127161042247548441784,3367337155829698736964179203257,68800059097207241285036877649083,303082807363423605350829432214898611397,285804384960600707011213509683399038151,69235813985132034476676201387209,8533844405090736984523904205,1870148244686,41945271053836209382297112546186448,285804709538530755002259443106017907921,15122317612913874,2341312181351504846707599446925935919961301,70581075010332608579074835453145,15623750214063327,145237972199,14981562944296168,69235813991036703948119510979821,303082726124846467286565897874597745902,4736615763168766612058005986942802564337,4391827956366858865457600303313956476147,69235815202176403069772645078262,69235818830280045900932190639353,4498792517521652513444419078441591969028,14590089022248197,43893531317140859200334999466349831,281815078043705989663732045959830705417,4736713942984869075854294350433337349386,679528484558416112003433817416777509577858674813736208,76006292801014731719675900597689718104484476097811,25962128096455789640779783696323864,25962682735907564155162430087795997,46710265118,32534807464790994680689261532157215,82949496030439603338681261477730124660962980271395,148457952558,300614894724007001471140751551941628800907973941,14827588903343414,127596536656289436987,249914985150582943811691784691282253117,4377674729290290404002019519845661513029,36696158793493419175712411322811285445383495,127596536630517536076,38050785728366271037101402209535688668452183,300704310045651841185856995074371159534841468250,1822360900955,8366784610359366955721135464,1038482426519775446144363,8449219597717706340391818608,4393156865380845858414195762944700159356,534159084437790516238682311442404734,118657212436439766400,8615840331279570308735833475,36997412994932236559293698757727622,1798197319047,14779204485354889,314843287427749039698232601901197349837479744913,142011307410,1051739561584473791108499,576495316749756603471949587488773542,4646336825053666954309271387596708222375,14179337922352552,1845984662973,1845986104766,2463369306447898536225672503935773607295031957362114,1857798706627,38431919080315151798046617743965319891850701,42269611266746657269405941041075663,117432079554097223120,8451390411280832438729807313,106551312390378294973906,244597423456874819511891398246761240019,1031694024579704590013910,300707152079326606307383956190327186077943698922,37808897559263787151593374316860908,300707315805657219689884364677459947923125147117,301819652241779611036573086726954787327768106493,99063207422,29938738205642306224463915299378687]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1892343250038996026859367032507856396629690267276224297851618545872559212811713298367224342807019896711180623708404899399905071254525862158997319823249361678602296863177601165072145602930548174895032794508730090170698924460412714395956781299442890047261902410371435915552225226265032841232411476070479183984437334686230653302158918501535414136169513427866960666870170128201993078675125607740896049492586267695262527987756495846200922867018477140317612408058290870502889510784765913977438818550545846500538368873902930348825925316242633145993082035634939105329552835646638877122517945903692920116770262010003514699785986448518878090996402068065589417775060536303510287041327965454454930406034094079463986254669208163883040024671465130373457899167449878080560580636821171684312168919943256234762110142368530354734117166895058693629601290168867257398142268486267134956524221025662845051941470304629023030085940434630565719575496397980998760067652271241549174762663507546565376000052865410657610622455942923214553462931857513394033068657158894465144880971634214091299681824011072163164504201965125865470912846046530113461056628798445816220863888897154014780532893319156329577286666311237119221955044153614865040735411558249911161636265299898963815406786402913364154299719306438420633852021861708627281876313421957367832548057638891595949778884060679491366298303841824151720620120605538287593998679196793915788240435240451806900438232929677485794755322082955399796795045627094892945747708390728622428459794004851041716657822508831220197905241337821198488787228176939494975615852801169718471047677459341831458242307416465326983697339713507520454415010422043569545629904169217100265389632722766741886891775534733453825864660796949834363415052061186894683500111428866909316491940367495875650239246448704835432551304556294722937007691359717525213019755766616949157056118791640251414473338638327473979514845333782456030294490850017673133549353632049092661866276872439399538204311136276994188129798790506009104273464920335654364661215186780036705345298197225062580068289603216479218022226291959571489299216487878633636683308739880349520951057429150299875173711085270577311076816998293515467255306912500756423885317067653206880672553768008602168132882484284894671436893402216711416727280228709209395979717557432166190975243997337999212445986277897658930119975779751030562097296030721287245652450871982535853674559008800608673204632036931337438469467879324463185136160688783783814800959507442155369089231794497287396868847779832840797837406211870382433630882451536113243849223902431113753211676951489271537413786929731674263950624850342648590516950020047078302292113926661753542509420564223429638562473691080185806960833138534238001575388761835646147904972639808791602626101342814147997674049660219013634065073513967233840514764035482122512344682751368878059404337836538980599125079221930449033032779291879333470514307335454337303835123659582900233043225788441123189128547223472967546236451303185824491043807537004109154347633843004377242517676491703354350256202170261861896298209753728061442046268461443144133525448385262515387709890390444780277685400700712112253835103776225911663443380616504774038206606595642758132788536050077662297140238299951554881261439984712670145993447131990055053907773907821282494602548714322342226576392)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [87698662417539290579647238662725874018695396103684,35977519652940279118522205458513078832436752,30506011840789485154589468643825171,532374232392669169241374953329235480,3070233959825051595828614075929,8451637450077511537241462301,14836409692427806,67237149145333539506497916461064902861678645089831,67237149145334869059041965596307346540899144570414,35977503702204329699531730612828355468301877,64551381169399259263804570179130,95142064855619948178544925005514164152033080834534905446452942317131364,3510122642182997101817278499016049692894649401550350688377393155950967097775683977598834350,25151445798269497118827035401328304,36707069096882821765197205771162066513663665,128386078372599273146,36957490998909505801869606911960789901481669,66819355034349912225277434500832,4510083247457024735214614449519883032291,4524704755410658809816556327182966822628,4539326263364292884418498204846050612965,4553947771317926959020440082509134403302,4568569279271561033622381960172218193639,4583190787225195108224323837835301983976,15276268031678191,1037271317131921024235561629898068583790449573815477848350185853063669978055153098331103752192248546872070422763251,1017130215942052630473181444300003229443675720276040097139000125691809753455770216319959069582100770474868548409077,68364304203378066808351541532413,68146426756463839879969295668990,67710671862635386023204803942144,67492794415721159094822558078721,14735224557115140,4575714142308998702820921644807,3169205088571114717585278277385,123161357585078851338,4586521565243390470135991539815485871890,2308597880853466532602515460541891543832340,1020286657173304764194226809969226871790922096147621767610549444364905643951791218667951659890483582028006941628195,2177967339659789561440058879420840522782503,4338039321449963725856814864168,4337971620718603565688125331241,294816913309251991391130084776125268880210892589,4393114347893753828373966620584115803954,274454940333379726998607673,2455354998442921792064806246717258875027181751342912,123918058931033347906,4912455596463784758257938601795,303472702211391326654404424,303467979844908465599125325,69235813991036703948121926899534,20179945107822791435933129962159084101898909644709009231,8451637449356935600889206608,29857420400348812579478538015905617,30506536735829361033118351235913554,37970849813664483375029323816408916,25962603507745049944881226211825493,36997413008230420575052420924675926,38433018477612088785329318810347419252430679,25962752096817538778953089885312857,25962742118342495460176383590799194,3961659608259324778411347679067,4912437462133768681051288770396,321692972949234104031969997296585807709,241938643055705769422529402674851747678,3307908780684086572792720856927,2693854246634682870958395889506,3644650234838908665829292250979,3248480404358026903089244673892,3486193907448908483640414967653,3486193907448872446047302981478,3644650234838908665822849800039,3723878398533908756916214699880,3486193907448908483642562451305,3486156430305742534773857851242,2773092081736095763897082582891,3486193907448908474844321945452,3070166259093691435659924543341,3723878398533908756920509667183,4516285765982939033117443495792,4516266421989107470946063882097,4753961791930654664802058639218,4753999269073784576075503769459,4753999269073820604872522733428,4753999269073820613670763239285,4635142517454610866996138088310,4635142517454610866992379991927,4635142517454556817199781779320,3723878398533872701730916669305,4338039321449963725853593114490,4338039321449963725856814339964,3327718239459457803827758503805,327010534009101211001715308070612408190,3961620920271913868842934474623,3961659608259595000986596546432,3961659608259595000986596677505,4120135278462438794664872777602,4575694797429831507103957063555,4575714140242945341170752362372,4753999269073820613668615755653,4753999269073820613670764812166,4912455596463820795857493038983,4912455596463820787054957565832,4912455596463820795851050588041,203386325649000752713786837833012025226,4753961791930654664802059720587,30506011840787713942804651959949196,27585275498158020602459598824806285,82950254462697279297294167165133973337140950112142,24442929023264137740714336674593275479185659791,38062793266629744946995662886192907428140944,8451637450077511537240414100,1633896208277,1670407886742,1762224019351,1774036621208,1810011363225,1810548299674,1834173503387,1869611308956,1881960847261,1894310385566,44947780779418154409083135273932703,44461201043516497215909049540089760,44947978874004137306083783570954145,364226483506657303170946981609704626082,45434994447018386152554990564087715,45435113311025921607346067968169892,44461557650050641426996599906441125,42999599746691952033254819246708646,4736716620114328340358944851130610751399,342953480047288922475410613373931755432,352258076017783333585737262795894167465,350928848021998417712833455735613822890,348270392030428585967025841615053133739,352257994907962838021518780606034941868,578212002633638396551788109022762925,578212081861802091551879200240179118,41864042302837318861018087232772015,345617696500746636946838138585965860784,42513178522738456154167635582195633,43486734183713736334517103643924402,38803245693227757678421519636638503999543219,2874872264247390952104575085562689161172916,2918428407213271075427887035313955492239285,4736724327786593931330864671223300691894,356253467677403672176368504069425141687,146312173496,146312632249,146312959930,5397653126802873961831221794748,44217812128272677170821682524657598,44217990394058842542234905365321664,44218049870799285927118155486926786,44218168734806821381909232891008964,4331965884616523138721411773764789704647,7883151592712914041070688202,139865724875,139865790412,139866314701,346276550036751212157670131024632616911,2836760639152245844196677129530331121489873,42269433000960491897992718200412115,42269690494910352269497032258492373,42269789607494636109080268566763479,138791065560,138791327705,138792114138,41944914447302065171209562179835868,343618012935360884847644034714212702174,145238497247,145238890464,145239807969,145240070114,43893095480028267547037878207059940,43893293574614250444038526504081382,359574185521410097615783656898723420136,45515688248320401180953658309941226,45515886342906384077954306606962668,142549751789,142551324654,2891205817859595998350817066719414035322864,43080907650892724086363831092516850,43081085991640702926038158618204148,144160364533,356910374003030539140900587506875373559,43567507215594198805125342282717177,5476881289317138299424765745147,44867027501375695995801217406474237,44867086978116139380684467528079359]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5022626893826185477620264544464642023303213093549774429873509706853953610504556952043962103424777474675504368324115894643593175923595045422895176622308267956682931848369863427806727891482260905311592309721516916899793780408790398491464311354238512082943380932958207089024756821845040901437116140377412903178736759377789533400683293599173781993159021733290144255939771047623496745484660210725796888624822885197379245447033819252053744459971100481869536931818904974721641519748435922367705982172421435554815187057427783795772740704624002465750734125994711613164472611739448600457699539036060083309541193204499354167895942555403918914142491130969277839060952942657759706039196257383370045276787781063516439408209049540381237272326279928691483555827997101326697776573706129571321909162897372627229846745232107386914881732339808066473195778873990729040358227399250785206695289011353711597478019352272128436340132363355153448416705879971896129343334994080895411838122966944063769248485586339099540453303648385814923783465898081667729595899547218937546004625338065235104578989744878614139296539505901303686596327097461638112343802363575680348871410551268554431806646455874517119246469100333147633327071985914034170565496483351106927722669367570482531675117037989442447687618163997175238195820173207392205160131148852894958895962997282343150853305523958855371288572856654790862347222570298671942604771876354204535584894504766554127001310823871437949209376493993254891445574914040646138918364395710431684244806905281685584077605497995901682926936336202125293689569112298717685274061814572138186622293093848467211239503099435406820266663932515182153099528661096866080051668146861046137728209188992080135441962389353540719191448412987325226888416943516757091854171532449194329557763703869689869065004830158989597073879513652365398177382459537686831063861912293515404399181601856228030312337521019737593260273720162226186820056701561242577247815649386955435530492302795507203648433577719843851584753983347561955761169603980892515914826629536877401346245411770726963312994720175610005185855533647286777461886090476606259295394039199788422531379350205945706960589350413016500583801134606805249628527965183086008181902410095988252929245216933815147925934946648209028427510782550943920932101644274814873896458561883425199878471249781713671070665446827449045839562724045813119660734966622150791542343095730310101310622223716177714585120008547059300660983970391903286943448706451147088794694099542919566117278922133793832201693573286788530862063106191289873132077850051105843035505140078459315664082425331145032766308554044505695074686317552702450970850240945457884422915368359013661108753096480938779479044077818258010571076628627326591604380516542385681700521235572015147482863157075332444935207408842103349821283339853361035045607900016225779202881964885977386883306022893331189340507464947235421431322069744179347275853207495608411810768658700808168789274218977781734785321869184901192175772928018821577671582174259662262264617445694337023534845667209806076450486688179305102737982724319082407461118662348439829418143368984204503892046717370260774447880599128821932894323479628273625764466443872060633683561337173266888360396991057344909116614488495713897822036888610233299320832867834485969111865356221558628544085596275851224181706725921979931446922746061228502736558060040694048790206537894146113870420518967482591460569419489170701008130544811727091167098092723187426827366778579973278130894555923398433765670904831312387333985928310165989186181862609467789795103556434950213984975769809028998500443696924813)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [148995807232,148998494209,45029346254945352744076045538367491,45029465118952888198867122942449669,140937828358,140940974087,42594209048568778996280188279068681,142013274122,142014453771,142013405196,42918648374063510722972253082228750,12727984721434639,125503519517135869969,125539552712201345043,126296249811261003797,126332283006326478870,69235813992955435547764557420569,304718471399988941741049022677611119596116482075,304718493178060424681110684923881805587987666973,123125328637445150751,20455298229640363235347434604442550517973851987677124643,302800885030518285453318558890430754346619901990,124314472455802132519,4571900057289818050750850008240311965737,8615846824533484254498002986,118693294010553800747,119053577582696929325,123125280256248846383,301819652241782613457116206974009190088104286259,301819652241782937975669865400735973245198604343,306680969644566860987596659255010204396449536057,4542657041382547483695327023655794907195,306681002311674085397689152624416233384256313405,304763350607989629386302140837575629668492974144,124710789224084609091,125539504332078913605,4586521565243464228630873813984763254856,20718701016606839406596846660610851555042986756149450828,125503519518209742925,125539552713275217998,4601143073207005451210001295472451393617,4586521565253371375722615702271308929108,8424816474508384708024342615,127125013299914676313,127989761602974455898,8533633080181671171888519260,118296880485785016414,121467801658526996576,119053577583770802274,119089610778836277348,120710959421247789157,35977481770104490156926902895025645265459302,7991968198422224904444123240,20179921359580829014900934773302682934369220396427876460,298786750894781312776087301023988765483144517744,13834119191926899,7191561612024858807412922486,107991386702428510328,7305214511344476139839821947,372203636789060907202314665587238901884,362234426820674038155536112635136317566,367551338803813701647151340876257695872,2809486209582196781402291442064046928861314,4476665639506340921022762555524,44217673463271946189131964608845959,45515747677905653096264588691150986,304413576891686010984105447355374999693,38620203875944978200125131056846991,281815159004980933183323050765439998096,281815159004980933183323050757386934417,2308629782568803804637782431802339120912530,281811264752620426047860531181550573715,40080557174451331428278888808519828,25962128096456232452716146101065878,25962752021863695240988312292726936,25962752021863695186934120842270874,25962752021862809743218582783793308,28234342353514140914939070883141790,28234342353514140914939057998239904,26773998937976510772478590708947105,36835133924361464179374987161999523,40729594281769365617581106337093797,281815078043705991434781679190300432551,3723878398533656487157964773544,52304903301343224690759486019431082717224929222346377879863257450834408933196667050,2983763296256173720537629672996855076001964,3005544026357473576047363135114132470995118,3049100169323353699370675084865398802061488,2967432401262328468139465179081774431312051,2814936044283696096257799260093623957002422,2923826401698396404566079134471789784668345,367551906622095302360655764478741518524,2858492187249576219581111209844890288068799,40242806535668758144696185444014273,4516284557057119418480484128963,212681753306747125441132805437084670152,10750206123858064890678817683408032476820674761,9278111914186125189591546844328878103845935306,82949496030437609496687584103920768950372559755467,1051739150345100409542862,7991961705168306560635377871,294816913309251991391130089498491751749856106704,220668399459952862018772237913366632658,227086119329023653512808891022901462729828137771245404105553506188071736023265,20051239430799757416204888411770572072635878150556981475,19721992341941682805469672339438365969410200414858615018,4331965722297816708465720133166712330479,754667936390335409542420921850995315415421818412002154578734193483458910464,576495772311708179106422151288789249,4660958333155991651464060905344822941955,19509585732900467233977011298051182872183741423842072837,166461458640625633173708463292381294205863655839275161852171,35977477782177113886943875799771513436084504,304843548426009376578155783296463273353378896155,1051738321682768973371684,69451851455214804730135746550055,8615833542823685997053450545,38802234160703069720050854289911715008977203,314843668570594935678570379348850577868122921273,20712726763467284082072292949295829082129080419753236801,69451851452852468560599247329604,311810407884748741370513237499567616751556401478,567164715056655078543093556791220552,64551342483773031595670979582281,8151553195445514046972729675,4601143073197098295116248301415473092940,8615847119681389467405228367,529029348137634969220248439609629008,559878120757249813249022404762638675,23684758059905810418489893410295223799673428308,7965372125988961606546856277,29856974733472189069246165476153687,1026900153086395878563963587329785644860012018205347596366461175740740344566513956044745436269935090695744870521176,1040127144912574005440675238303764417615738403794950365312965918894187797071952987804606338807380466268144905853275,36711272118320581806446543124420628326750563,528804409460182703634081064673188196,7965365632212632336587397480,281816538179116166556351096657953429866,2414407931172433460730649658735224484056150956939629,2414409046231471458744746797182794091349859421493614,1051739150345117590460784,7965365337064727123680172401,8534839054684247048303483253,1051739150345100408494455,536331471165347983835383557687187833,547040583436076065819227706366204283,71887648705844457999980699097308295620995974725318646925246779439656293828140679568847987149596151812637130017865535166851,34482057423933892470326353610348932,346273872907291947653019630327359216006,20581008925637500483843748079852263912763809269511461257,8533626586927744031986620810,572681986059797748611834502734256526,572681550304903623136524536368699794,71879655311674449846948661668029234742771816581249382481639089243533650536952383664163467985185208315038955520718073338269,35536604094595250968443156842617246,20586999988186800220918441459459154129104883553000331681,35977481769942230880097689495605270236207522,2415138681991098910810478206194674275027181342136739,162077288181225239088250290631444525340301574111832641214884,70580908382810644895949970020775,69821924937818774836967558989681406711394677388193047108227983701425892658008703918134630705786147437863834942810502568366,4722649634814009722271933780220228704688,4586521565253371361702729918281860061621,35977477780797840629455698809803182216157628,212686864563100137711684613937781184957,2415138681991098912189751501159994340863590478748097,4586521565401924166416975551269754968514,3644632099475280368362979760579,8425041082045989695397927364,2308629782568823617723482925987616550820293,69451851452853045021351550753224,1038482426519775445096907,1040127144912574005907954996977167012219716089350645950569596390262687151702269686036459841261079486597034766604752,8774371986013095716327013655881626677974115025514112939991050767821764980916648172140884019142679106743045946555341269,70507835061685976899836277855680833828141518730797686424942898823746849091903327050350804748155328732503236699736911223256,11391564077434019859710293668678783240843276061582166880680121833945,6261846796260381300848203677204007993911504417320256629500245313455078647110111,4601143073197098299838614784285118306784,529029348126754341461529853155187169,4333299087964590370321682623699070589411,120674877847670692326,124710547331526498792,124710498953014876649,1013823467985507073288313055619723842909130759247177182761044260003892403148408847631562181392375016140999583963630,1007209972072415959085482860006189684107218595315053673145757676549287414232460607992872987161815991108360122505712,308777484743723761585354457613269256992110713333,70581019603985004606715928287736,303747420935432045086235867252012620281,4645012186074787019535572802042,1413674296753898358570293827013065875027038964335073661323057663]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2403324051198851304806258449251443659794986156959437969679687827054331423528497332328287969106261466116299290147207521390575429404573346264178255724031496068984102439311803378819590041998580415340923393816762562408521266922181236026326634875745233423846367490088165018400800994741920336081337970563230896145872121219863235183947178927639758465420210699057318563870006899748173288457393341705460598310015644142423512409798546402237246804747622877996145233868975883712427715173243382090832305700146493967446919350732712221651292233529882008923923603838078489201940562974993557798313799875921074240578578697101103894524762616304455654017491378674532105432951637409258794349216828834060444204241873589943622014628185414536119319264328990781735178234812098567352657394134886600477288211564386670212542575251222246940408924121982614221226196580136147025328973858584998816412816712668066107054937860518520752503393930309894375983052850902537355174527805280116643516934625354791243281599767352489318741488547325547448084113471332193222846849737988462189313826718596930994793112019934737153213525865641014525887335712060374236868453012487658671731764034632560417168045786348385047902688974139411065768247980607837604836534204614909753629389992845158881236466001163141501164856972453148670285274260140630969060523917589950592867007696224366133339595088525492855459560098529001096997859891728761465652720264598232503945835310060124934492284032404132192012040283625223907928366208432838607844926446174391604393205416086371711941626369834497553861779525474086236611799953199029953580477521697636703124172695523964386680548665001269997709898330634971106782890793235911313007451015510245759650436852247371841449287153200931406706343355432521277536946948692952535951279015753983346296429905604437059514880774494375136898283900411019824963424776211370095020804574926477825015377862847616243883537128624959041017608357103444927773527670568775283909971818928462217004866212632310451640301420646188811143764924809480801926481192667072068904124454567626763682570975463174215367858393383544728847035774312256831852298641940484928026239227165151882499559771489565612964279312636241093865439944339097513309401240087862242190411352762503925284540362241759985096234940027714673008829710411457338823356006033642088962952164141759018771154053234129216092124678532964379450382935109256446416646238843836178487431472351635895904699101619157321504259634062346170844333975127529989899934032838458546139649555929658633700533803475358037918045090239031068675932472037009792861282517833858699776793046512927824330185124273136265570304410534767639775129221735997615162259459242671416465631604102429052863842695324866542256641006857468619424601597341315060970280299988409248535512490430246346017290110852919086713914803032490860366142472867921239313478782001449746294642427321843294372925979075477677804297689791425294398289515078745797548642853508542510195159707755608867298804205560548466738529547756226896065440359512375687317358139625458879948748593380313667457414489959353162021325402835676727462598561103704835832542848978549465108266841418508052887238331499242145276914624056526904057242749443925860384657760150705066112187429822280890924107165218773627904748563695432040674340452113012848899777977393183668709471845402640972008881061912160186487166566150507985371815680148113832518719238099406861820871424300862830408382923882449938132971892219645893370262637433434603637063504533821197690963274718795539247578742870)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1041729107541934894619140,8533844848983537246489582086,25962752021862366913267822138202632,4736716620163874957330856627724289186314,7965372125466544049503443467,1048517509358860717890060,2415424210763712664900197061250953437433021163739662,19784839833922954950223865961004195368626522708307450386,8507248038050211569595914774,65252272841234244872074148289048,38803245693227757678421519348375142498998809,4736716620114357355759441416728324381211,8507248038050141200851737117,4736716620441173526130781809301693176350,1051739150345126180395552,71888039059023551586344954989115862817085988455831343492697263969616293007007033904988119578977282814520293199529465977392,29856974723800044138110248872811057,4646863663891627600460940204167673256506,124299745851,124710692467061365308,124710595710038121021,990375618839093122808344240014781696631789630234572102428533138321748835714241820770124841679296546392006256073294,8304952960651655355388408270325724163922443701910374608364454049952799504005074079400380784040634297332993260232219220,8369173125208409307160058457,68560266232999867395110442211931,21268923138627950267276329494016416511377334763762227808,4736716620163874957330856627724289350253,8029427806362512593719863053988286479471826204931875588925153345647744303406637423199607397151107389466159452671548015,4646878104967265400450282054610588899953,27585225986601521151303505958017652,4736716620045032713559460121333972998779,4585639426092480403277681793673,25962752021862366913267822138006155,307071221517524085315119916800511416974,960849641933432878876581883946120675727643201126767276,1390409297949766596364104724734173960942546163507962905477880498,4677450348870318467740678905837886708404,721433389630262100567980574853282641040700339219864262,8524153675329653200565028437940574626281151141779746383714570349534539883052366317017409488393439334100110166458473181,8533844848983537250785598175,30506011845625926320801134388353760,4646337149809901472025286522787135920865,38437452651101819090262131535742080747641620,572048055096502622867272781386002774055702065283790240412475091156302389364756293305187781447996016538979651312266909046643480,309093609473038275583292054699887041421886371017668807785702664479918330106526931412890823358796007760654303227911127,4692071856823952525224060317288225381344,307787725939031870797081562267364207701066947554,4722649634814009722272059883210698726372,10750195229504924530900638385899874640948468713,169752217435575359644756892615878864973925425679316054088689,169752217435575359617532972573745760913107407677464670903291,4722653366836945422578571457546304429053,35498386128605924313676552272961488390560766,1742362031358817271238544069833216178002943]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3654910116900022677676776005335905881554334582791512072485461002469673020455268970959996982424263694234541996799569876217904844970395454684181775898625408991018797988372165712283935577041348713671512182213219223095299197459704248920183323376436859825482041910040165598821400663896648132939190165687312139707849715477754604336386110682531429854533205497691813812195074019613393025875979954493041407339222714527121755396917782916473988404475719882110994040361749947504472993870966153662076803061586948119203865781837658413632395960807458862390455610871473072660793379098006244182638658206096112437578496212049675605010163265823287904823117857810383393231266725504054946396567633990745092596134933931024814781439124209825269668720696166689479860700139296327996886727926751985357637149239171952998646094369004029977511716676042465627344493637720310026468372430749582918068230476327931871843512697347037859790878540104793527391695940265195516720597481029535022835877622475729780197846714287142290019814642410845822139516858866404717136270462344862094132466128560802110211612747189063014756545737095920875220069971328941108817927519607505245298062502350970281702140103734741068231609262869508899911178815034395361217516055490740580443139762824853151461488624547328871848118982424380942322181587630501805146443241935881722206347020739902407412962735000062322197262627323754950493480912666896767754222928954256979326057623539624642775874287079039089460858339616932298973665816605412526192758083014713004956584553075795718929179140951915472581151920964215195554831121772876047808686108325291210955634778496268989085072438059446923811930116740756464217752716690054473086505148817838120019201138259902618711224869178451273230842792238404610655820168397824737876810656891984972877196884928653856414352043875186539868484228965984793920321965232139108337089823879149263367350245200067188016375425864723808438635528244182011205611846610966383499761986885011253890411936145773263315147574363197352123490807625205376282551375251456049822213507236674549414836709396363082561103385346853882678626969083873295466633009485334221295027000083985791225897476514257066035982041952324145424657338649725049341368155393789252821276280279393874237339548407471005329122959881071920333775725188292001593951894951197035948032769209970042061939347917936789716354864083117949208641633634317427141866122264303567568701256794755026287143836167199368759993059159659832492990889805080427244181412083822254563736502059710139302317185712090710913879492217929053158733975160483399166862823953618034212119252627211794291282861458577674707018669236352686742712277994831176258410552168770545546602658097131387159563593904658035378675588958608790626054350333991627407960534709155685057684696024716072578146824721347525094925788064476748648050867773578006034610932877708603161975603287257478443267024303264578622956076382217255593676686866471426640515896289624521421176507958741048051782353)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2604039642003938699532333662371347418313362148072458,578212478032840907416926284342533131,4646867233595717843154934818883899595788,570911811031784087796875900380322829,96083462662540210547960786756901529589815189131720883713347686868360215,129130601496,20721706229928632765812130540169904398689067396264008736,4736724327756878534389210805982197095460,22068054025910384210657657361931301,2513356830423470856670441986678469306934499838925863,570911751599765191739505286534175786,69821924937818774836971386945464459225449673173393119366462406018247343404721835472526546049678248140238369208549777710154,317875932826580892651647256735323190876173245520,343615903852027070285589506895770360914,1390409297949765865613286059282714859100129510218547898158783583,70581019603985004606720223255650,18957027375517059981143729298413862979806665833,21729740581577070600681789520631849515318954933934498604139249931490578917093234850621011240786077083233811477666245834203195084747631584690150594,69699441624735570963333232794819,20721101903684878206895863751062678429134428667730107591,8533845291507447745933614281,70581019604872646338391249362218,346276549967455585358185401227994864940,177986161394184759668361049652250697563884341439154378974580175915466999061926070575357309763800174008698008845485143048079681315540720130996417174859,38437452651101819090262131823972456899353962,20721069299906069720510672635890986691118981927827250542,25962128096455789640779783964761456,50421506630665383782973283084479382125175690554533008705461627,751348133574294689969554751514665679442608265607683455,169926008843429783985468761464573150891503987014410952722640161698271379544836816581362418615161660520207702611896712325356428707,2652263352703120497811274462025605214546236363107512471390243457711059883649360799100154912101211529665311334931288766092626279343184691699143,71897516734960966611556292757927351094803523298519111007043722796774337494763657341087926438414226816566788481683097230794,1059814885991820561863997176863588975258946285728670490356155263919069033926340497428685324547637209122530116474228825568321646573570251191014586942813203910209738786721657665034045232573049943642922393087]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 252967608095732451491728235144321290851339816618027643874280338459644275345989667408747030860940230213284552964982213179927242354696935124367545341361649116961296158953629197027386756160303430946984989141120596997101911146752578742283641618119498167865297273391152551278072945080021056805452485051150035209013268191765621263709596731481481167771048730886609986520780448648116694132229737052209556001377258354957665896014998766967305626224837520937086176657100810642353115499378701518798257552652566068924417521144623155181628301479917344384139015819014739391863483811948680442550166658091256907145512359031588539525642990905899713205240418589090770313684262006191987287746929030543253797122413156366156612808354304192639375006111531812877431170481810205322705544433949832987216420064936075484551576386122264969704343545637122344267122357014630965192734446029981415229821033414763925641570082777485871353813710436545863548305801023803509851016691763670414465894367794507458421598128762707334810660238791973531865017180118774203852961562459191608241233527805139580269984966921018740014793074312112214583457137921412946047334543335737149962286890607732807462555635439291064236829799056063960000907294928495769350590595065415454235420193621625345961975352939014664589096421074772067326726908515167767786746998741660953401490476811918114898431902944769474356597693304391616252937682317644672022014696382368788185292166879725032250686113632218086957574332288832022599531371533839680731896303445555996782385195152679172784670272396129659439084978909701312562512172649451118829541010045284877786184273028894667606344299940287188055430308067518681719676498572511114526205492633550783978067665806470214552555480934257536142858790660282592240726652797564824383995053885546189099702593213747392998059154444634304575629507365615915759149704111792771221079578430108127953989641670577336620946567288978337280271870451996823926808657118728497967304763519124724480948635341042032505144928248462533154088015734181544424078806220140036874418343041585091394114662785332474769999783136859556550655423708380925082315181761810259093491980100009287769554200184440095282615094036517461169602220272389708495840665397346230686883204883798727991694447681671686780844324426608853385008559275792608503363434992767829537232491885594911776367906750007626114171173300360606929176515608078401965737220567520537587717986676802932317943828816761212988285513531472166820363317417840973175054590185352627334795901878926075327931028471241612902202504481754280962490754819667625508599222948552192343658926715133479942380257120985669226489981064942452722651490710990162325214786981457767445626758200612336825936731746811170865019644485708607804624696542475550991682492932773329687923243993470285633213641508167592363378041293193101774461764376417214283249575916602202644749705084459018776175321412601381182492166461611701)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [213353750458259624867289424996598161047,2918428407213271075427886747050593991696212,35340325066742077302880592124989790138769482068415160969949552767923035998,8523184196511080911348734775243211139966731687664895717482880397369702524020465056858510609599506358582988085003394946,5546280896577899459006290206595,37731153500126742624913580895678755420586722338785122315180363795813658721473292343991511921931170202589293813637,220668398964796190741101490288544063367,40242836246231324307288075592310667,69821924937818811541908221755319861840813767129057949223988814699683921347935474523144085327461348291133153473131089862541,8524126620119099646006710430882773015713199751602338655454916432013916331359027313426372640083431640584980128428302230,67572543208079006776340820431310429258363983773843501918660837982775468678863444940690178267007863611872983766772966596504,3010985219048204716938787332697418735460249,36961838242233895130197110287534827537276828,8523184196511080911075328434645334649420168909275193046813734218508050969467243731057266484699584368180048937875513257,300704261041003239285356780396527449012812488619,528804409460182703634081064673189804,166460791146155593078983749959572881442858035789282691620806,36961751691107740091847378993434259076784074,7880733741073656191928868811,588905416037940126423710421996133692898187535160521483337315946500844008985757822582007610690011801916379135885479421784727508,38432006945492940115365307640112123171676120,25962445012733952466680137309921242,4391781955663798900387971214564325957598,1048517509090578805071839,311810386090721330184174050541118525898697514981,4736713943064097238368702820807143464935,359574915797101804759550279690024591336,35536663516926800410136913878687721,25962128087993308903481781278220266,2603973855186766480772053558769584221578207288139763,8615847119681118952646287348,362234994718233369408034506071582580726,2463369306480567637292046474981127583070128766558199,165332871431999897749390626681942791348401106225785787752444,1354409114084452124688031551045665141132075569232399872896901119]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 526032107201291401380418766475937709156928345401882276690525569966354883230200837596412926730559699887022972362033455555562308880733529089780902269685213342058298698336306640497145226522264107744221869441232083757727585755512161686365946960632269909274059064998303776581510946949144174123481513432257203276769491022579752437031123127170596367945649809072328142623056754170970347274523585732258162519676090022948521538927240747241723474424220527155693020943065447912460626051551006691013022738294828112944942998110960551219916169049333302967045933522041438986948754604384229153485262218037430152185899127862538024277748028028223047939414648026118735259489899242230533808621098563546247310487384998309974239151729928737121384479743528061383956118526116512870677485275108338285497196726968427431355130003164204353620679778205450049461950566939352214641419703568582487329444585227404930315477352134853863482122670915661958158022928579091295438914473248547630930220565973498989258049066807842962631592767151247964477106238195983319329354139981595103834830695772763362612474743383314578377580979675757001195752437167256775089692813120763997259418461745797651334240582020649566034852862171974378912882855362932724996857121378725780970238500608798024025466429880075189019063893633032378354480412492906162742206038912892018851741898989043917160594330970722803512220909601073134174475932121752182247980269678930924169424634968057267067528911729288852831191257588776429290213015565599435107056215509440909233912768990740734374267085125550625801350767160806046400496535691672463049160719856139862116553711084710944851895752626678556414588266019329074548587208491755685089453527625071740081195712313389423132746403150808727346983108945339655659903035011603144037378462730466355391900583764520711889471939997066359647289153655312460637364514091021538269525409359729172365590978995421222407946109372990978204220000186719496118593592648457798394161809298000228305337285055522753218356770928373973559093648784069526170156659929210005904962816389811900105297036270438859485480057447075337194995159387578466594398527965527364914073018635748355207783600653668845921453515228596678437483090209435168041157482859985546526036287746232321322997447821077653547384194698975646617420695814171004811349594259853303327349637869685963766231743807427084420475891892219407880204288757051632145699831047888052138618501123589994199208678072560260066781851817921723279375103699150271659500358590991792795038658655161411227436190964634349258966740592856975055323667718694057503669315948501974529832638808715275283227141354655923702820719136727572126938922840528101524404268949054847346069970330384814776378417354416155940643115917892163385282891924392758388270139000469497804543771215775605029600649207496785879767473700456668211958991958688727197635169632425262975461532974765372201446838109444)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [165313915770378732311850554071699309484798998977262714462209,359572968685790736892893469039371952131,20317609429012212009515594583560974406203393728799940616,8589250751613568313783787538,20320001907549465289198081626266672389718198073461678105,568949567130793450269223301359443994,212686297131011091915947022957229285404,3442007814216028720000129296362928334289864917783758681758089753789717456114411522600902698,281812643986190080376190481306280534060,291119349327285688964126331931430330414,11196253702247385907172048177066904146567176242,348932328978089941913235714821726019636,359574915797112685091926811352596947007,890314388071227231025640279246937241996654705637598839175404265540,346273872986520110167428100701165330502,8615833542823565050775150664,302790409756201349773061272433709431747948683338,169747532534715454169480858117661488408753001833869227434062,4736604647715057388942800679117383376976,2945633723661923264226420812182642966241362,19787138409151207054983714967593072980998935442826043478,11391564075275595671370566114709766107522042178821354126244600455261,1390571786532665487227852308924531995547124289406901374934949999,123125231877737226352,314834761338691853084510382245084911214282154103,38802204917687013895478422843031132371427455,27720473550906207704194315576672808835214966289644497941059567659033665664,1619390228035835811047954692785619718929309918994473096,2554282799386804812248415972321582630635451545854090,534546619115390932370678383077269644,92122550828898365422658803936889076588796608692871356057491667226304653,93319691600272309985501740278984230125340151524762702574427417067233427,8451637450077722649916711068,40242687687381391082118141999292573,19784816082871082277359437772160737845143359777958633631,19784816082871082277359438089110864750470946622378451105,69909260629505039908664060518563,69907498015659915682935819313320,2183418504076092326793550591703039799828658,69235817621356081910089396625590,70580937397031036222988394537148,70580937397474190655024633323710,69909257002873137187029310808255,266530579021719426558960397731397771456,70580937397621764607614309736646,4736714104946993145761260024629029118151,70526136065858924949210024279501270387509667065669648577186087903934487773676471355752527130923636282683542767019615166735,20179912589411360823342956145007896078130231819311882515,4511928703728308103571080319454022836501,4511928703728308103571080319454022836505,5040496584281934004780917666464718211929776416,38802234160702921163622904360303588893794593,3049090863185741794790090728813299284123942,1676255429109109260498482363024176711849967727086379305,343615903852027069252409709181450133803,89399533868,420225425039070986362108467293902436243323856872604883380450179838960043917146392207689,281812643976286560061907439098766041419,32453915544714886650755825289896269,1923921097914655393468055946224020426901948416241788952692058431002887896191235052433925704364756934997,567164715066326928920746668296511838,567164715075998335477663701694161247,32453915510864815857366645963202917,15808234322957354688555318798383717302103890988742080437380261274770863188347616213085442560960990258766202,1892537380491107175492162837921291217265566118246149170145229186735693022295143227354249969633490739580,1882544196037971665674370184967735436514516911171530557148882224508252114570715517,1033518529775075091406958436483818954639653425340345403749534418076475796015881501354006112560375786212991002845566,52304903300349332732464985928828212013596538081033294465318563706759846326087819658,2814918761398737295882918206685749870797195,29572954588146022988165950301883985626046930978362756324743377153685573601606691620709186004746964700603944166438630788118682626884630889413369249268062757034563595470038851498608271871]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2925004677721476002956697018307287380203343676363553814143520791867687923956100164853807909774393461812588049683612690286455918637638744811414491139629041022682502745272748603460978992152912813112745205246966803002402534088014273253942826114519266875586942018648370577229445573016183434913935220871371995485070351829505293649422433582753857358982280723458406080974620773661408035865493473317371028836339758495673170983201228085718944746813253562111914296162681887664125913221255844379289884924056955568492449588639743470333258367413754692539054132840248432300821770582543299879376315890869062782934682960729571238959682539885411773820466318191488625868637781894785736311433930143150281867967672118200161394173433427216494672830980726352056118969360888310154884511329852835033523149635140479864746712173955733120437233464834044940610423749559545791593498359569516248368854070148095995172604789461466391917641372254183949449166566517607316207748145066504425878710287027050007663726193912086608877267690250514291856935083201480797081556558385953408746148820443833339053874989385707988453773203170024447254245974460627473369398135687257368248573939088357818722962225510697947960825378169839747596207613270887221577691799272026444153746610630599198560781208747285623522665890052170698194658553550751069891152012979278973948988688148814013657125390647217558982056233280048463821433893274815878985983579312175264383337483180662507649492746856415172914866806466336507516026036643533630449599612760211813426436163899019971096964391396396257316039763902082509699489829989242638563106916511580566232974277543111011777684891896287370936840893652673896154378929265903741061077370058126915284246566298929428521413558071997334263798170410294121091167732027344286902822922842170102260497664676412397209895213575014946860925473657963726588255946123213234801065040128081290050743215136815534183421717124431470638831835383269351902937910454603291773852709671817237461521526679774380809850798318868674001410819798077028969412211356338530469249919474060614779796865240435288215234039747956260508660108848736039074727174673280705625242140792572879682832394993276761522629479322259780944964803417560148822012329570729042549257171584991320614060405788806309716582015270607663209997256162273838981133731027607538947198595996311223795360408341834638303168797011776840898491942363479696072974077473373646032074298532048756557174095930016011878539420849194002806043929667014662668264289484563903732553127595544040659490904022210055504600701635907509459001062656666494072240861701987672929664768296140801850907939215683085080559186592128869631098565212061301200105992020754364459463814255708461950736395377850221524268457611384552100467201078634345901934562438947909527465424536309210712341314275445133421423121814528599618870822600176210080062943462019312651024873093144260336520440152426796850527470886199293130913520756634329501575676184511168782440107744180889567998752019570315648098100878705396702179293939893203540760307160849419800917182292977972962769457123421949658426432312860)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [432659885947500750424157340229923235089669476510172661244166493440513902605542293414432,8690642722845804485101831047931325608001275766585218726080091864088549139713282984508541212030555946600372363671478823,314835381002187180021132266651071141052960219690,317867902246474119465613400336586009611458421292,4736600849695190477954437370139082859058,11355362823364502300646723137252118942117046034370419462284130427448,52311018572050083654678931258572132246861582343277928691337569393897986301681345105,9833215819299001724662858401017272291538630223804027380310,528804429267223776993679060678845096,6262578576603649195443523029831404385698513804427770019252591899183307368276654,352920174848340596924504339824452706991,10036544168538689185530468405934867597559571134,13364714111732348604591701054101844184423554263557134754566,266529037023737794630188147860573528917,694488049139686711616570598239510269451271313093305174,4824313250845075899642571645737869272623670898444831257943521093697547525527653668541679732143396042543509248567880646043732386811,22068044119972070678404813124150269,1354251597990942574295722233404796432537044256363540744067195903]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 594484658598469937544225436781338364523807519946351595650304339460323697335977467090749346960345582078943171276011996227413134908127630351864461140310618210895389686329983492775732035686527109886789044911849748340662204506165691693987969654965251565610426280491456652995592663887842042160102931353524973677403044942577868301258059927462407853999753758914656165057449610804318227963484336120707379000635280600217222813697857636337813638855094371882856176300146964737417184050051207206155751595524852540123560724337461719335511489513135111541850457412002787071627458428660176761380858737860138805338793857905908124990238268703742234389095911539981004997819413060922848404559662924472805660991403337946434075718380014278396535462315164637957073045309719084617321833837982223233261884715539458862023887966624232914859222698464575236276875731728994300085103483378022784588598784415272516974386546718056499087384995373196943089019722145817464185525780607505113964274693262592130859206639001849116484958457767191617286754222753429416086246486295473158332676538525678212806237961800740656916028838491720075062942467932394677048025332004939220424759420408536486922462161886449598525161879236353906011658367195635960144932593101278111413243526330524178166327142567463636659841510118675871605384487657873861286170743466767907934600273567906547752139530338877835718967864288247038831635283110341823429213536200195195956457939213503230430319050716913996437687430340870986310557451239851826373912631644960320766598112906984223257457432285592031279479407206963514993194071781106269413120089391304753842970909239097092137714276316034201394040986729262946682137866175317020275282734108103377004656383810178446512462717859933950980170407932304934477971201732885300799113052147944131078072909723243143767854894941822468666465538806985501409393423391734351880155277465127800690986777102360537019339412956300995276329297710380780595449963545936290834647112377972513817553639059952489298472050149844617307483187173266382278592821843996813543989230063754979189824063971193732753356688324492821061615643836039160772725562028274371803990112155409131845147746317471648540656150642444033164607940831447875201344932314872001238526663714869792513053603423952131327482354709357732526907028631902848377445776054682897396560592087336725774607975982031407499740887150423125761006899827082412446091534179944774373447607647162576067203049547823529544602821293948779748312869379967590679266836698045063060505414218803681281705107590509982306981405919455307969152716713628960468992441952987255297825296901946747310174033059117770560161293931435955320684156453817323543108141354350447866194181535413665033278588205883244986617408386623236323324421021223560166564091600547682107156545525220195906771151129872295566700439139137193995405472)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8153971047084802686198686883,28204146557690744807102949655646508193545701993745247876899343180996397735757508823074128110763,38433064346607223394665960183425022976599214,10876822690042651923340872751966688133109593141961920656035603915951,3169205088866370713557492835504,149024513021009330184012490262009893361534419689555954118370945655921088320618415211020334863193679028,571981239380907124070797055346208490846045142080058074176003009121881137300106582974259023743055843799832232196599936977052967,35537267702999088503080713903088939,227086120124427656877253072874521406412452311225919611413878660245271693436208,4686210230501190891651879900969645984572759347892460890240710157091750385131907953553768317059939784891142864552955797500497863992,302790409756201268643422857827027735958943540543,38432053344993552248673372195764601705473344,233318030858801308097145271362351910711034978534284168446590775160236715816144445535200734866580827,2652566435333388586189263582060987931315578653486332709890260892015679915673959000329266926069982816863073065221387856329318466044577546610085,323754186267364184634189503138268762828205587269599201844346009043808435500036609459556044449532174764839993522201475706192029138357954047]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1059890302376185816170079043526764109777291987034795011681694628572426610936975563642067448281139413919695465502718903397249441854202893431006267392559861470810381754754369794361654925343930079403950478401280138587786879778267262341150545642205756995930435359256941563782631923521348512703297507449083575667874505213473942520524647410747525403427686779971459937124233520813705744442239454270877815706847598548292652173811289235092611159365935382228260724229389301187028703514723552212386687735410246886149102238837944582466338083599408070015546388355498882106873274413947813898766061032800944163984091460936696075918902603306834051018431675216978638718491326382007919651854568503582252206690061234071138033836105796354595461350763515180042461066101784651186287838039194777168990915477148439946334100743697907968313562768531476394656562125040864272976736962119717850498319071959295592417952926886572737962420119237176424094550045068018392916366043030468719562989908483021709633609417900292966061386957025840771021621497150329325789110812813782044979422337132065257596458814872213844988906325465449502978042185464968541114267680934822640838840031923653598000827401718579794743656232794903809813524377550342116765634426262973213093006390770320639584739715855323861709817636408847078950118550405094561923837780393273899073936485573178968949413160117428711330681919230749395168289711725082487255949505082973897677953196066413165440360547126056890456528888200152388453692944052052576579306926282955649434693203756476008770774018424866258913566097422389860649976813788239451905402518996224882424155025233546968444486732275099117078242424798911586559614943997026093506118474953948456101503596634026448232323912249701533364508853489417464132372436401223863223772870467489668399950121695640787302584486604235043417917907394581642494142836025619523446467659440409006514392260000127479700494958991544734437892118879453566007253032346105354716091610192768181932017001968181975594146049003325098489411973045459506972347555871913082690004427940345625739122722983691220931202352666662418780795027600769234666419503069700560238741057025274910002107589389788110160039372437218212780124671656471235312581888553571484146180522351585064421778823766366976628979618722107939735897121259009401499076968779874247969879352324914862555868099441106338192409428517691683795787129383822584349064871437631229775658033402392809926533253605978238238943387736736447973588596993997943699295455311119169850638375908134115942936600242892271096529539941855176995857789147140778154550182537521239311026322319745776548034859005890857967927813974692059060862773189047577983993854874054136831665080715025828929814204211973103989382673649053985554359778262848729110752074295266254038269958)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [70515941779461418276191034411898586735762905290022867409400883601632956407139651579830124820748438687278831468100494698193,3383846878047382594643418805030983960080288523257783470627010583406325,69821928635364639168798468670191466167730105060525663689794015523603781642030608896251352084066487488507681409091355387757,300739714525800978816941963495115880512849291119,572048034922675450276581045567915537504763155016621023856088808443205403583516721733598232772467644865143828098181200781354900,95047784197095283090974653745749030374417808811811159748817564617732676596390617934165042257939362352998824404948105176972201360209130092164329051848749197928447]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 257047219841149327803262062517925839628167384706333321669076849599933570769556970603693301677601353064899454017135784587064301822025104512442905585909676817446135982998356599594538871043323602118900394762249608578133089407591558475658643527375751734443587721645794352363206916696663492771234855055600689548627514107049300085597710837553295148309265988503950738991530878355605035142284250323900560406162333026938711028097970773815820963866697606388409554474124933052296526188235098954772194628828351205968784632885513318339898304537952849621543664604976638195532116265036158843332128390461546633005779208347158289535932698546729734781967283124505635624277226263299702346689563197238334868805074155368718211187836245620043679402034233635314205590122224086844747080642197508314157144525068997244181618098443740880290895273816221544224047728869295501020396877861054060444995593127614441473077132342132718253742148496839273083618373608498919516872910325968460474621767481104051505309802395069973593652421469465969320384098588016960838231069709282143312768940085197488016845702146660217716368202899395058773284851533413997251976703719484972631588429119477158749036214458612509713009984589948040375461622222553506120691316825842919752422584856094754002828448537979449328970777076791277755862051039905240989460051546530509203696081731106908667589967875718060945046452511328680886162832484695059824934980144184953931267069171846305282972363867261212960850253979073273079506611742023582290445126511909412739106066071203206561063085251235775665941896058411755620921022297379088830221767914262036007495442704765868445360314269347578561447663240837455126393037371376643972310430508727081630224021724558768544899884749021911763828742833630433116805108375115503950843195659361181434632129888318592058256736043354794910751266295211473900443832370791850581081609913366048709228022057734070142835335797666319423204484281928116753875231512637421020768831035603785590622016474684518977455294542045785040147085591177550946966776549378404112178824649104346769672735383210757905348777620005248323120019865664979106667378878147102280999963766517439519166120127113493328127949770598886587950619836223726690362473264662631176804440853562318597799200609923718491877277196313902062156717989134698695627844037345242562100416112841975123435171161060287383805766884607883313801189443114440531628257032584260168177565871811408030071214598588793555391122697261708799107717975147989031809966385763111068723726432860235707400755428036264189275134365979921252464444963171159324846435329995584319765791714914335300270341228521001885459481128963039499240645447727484007272307277973136955922800741918326750085499297297769867168597994452950034210638278320541440322872147341552808264923780756)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [13364845814587690340936718302864637510997961252926511753239,578199712603116866558250497722919080,25962752021862662169265993644681397,40242836246231324739686423089129654,294727536105215314671862297583694779465353767106,1431754036076884879399400557375672915569881667429706463470987467,65252272841234244674155075905740,174774662607041611271186391873590573101154119727354380855509,2595941752738825519873451147594081671926546766932359,70581019603985004606722370742666,20179921359580829014900934773297844279611710086200797581,285804709538513829893120804917376133518,3353967334415079778011330667535810824640898580689611174485474805927703154381098990440655254,1040427758363169056527750053057291827321797962558006963722379665345220574927061830795001011517550228396914071677401,578198365717096877491838188718500314,8615837084598515163938793947,1050648615683400778301620111377805613744628960991824756775633845858514945257144455982786355259067884078186465700317,1057562725047086943324526742254753421953222970415810850474996110478705768627081863240343485110312643139912482269664,1006909358621820908265406424743201000946784249200956207503581258804699084373409988331718425113149951752919708707304,559878120757253355600389289494292973,122950436043996088735177768342183236064458110008477948486954654373542167345224034549451646596510669559178570233,1040542800307507281006621478408703566054516085683201044905964331242985680796376113938392196696319645681341989759482,20181111024991119207273578566367028748883890927726340605,34098123910056359200287076755967]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1735372429163765489165654827769700828938803056461758152117539524967616107082833802691264945908760998226923000519327128808087287130589601166138821966363121622949032397784128782932556583007454148552677443961064998090886303583703518198361718205887869363215535168155581626785485441057635571859975960258772569940984908087324060417316914054912301254006577961035125320324868408043930512798637586988046997045813663880169108159533281140929915899490676211237466872019943456667825122957386157502663054877973700187712557030527350950169452192584665863841961377472905943021882783554304954308370867160271163065391675991377562764996873700019851289106727168899498327079929405876845130415282836403838510523160244518156622967344810393032227252209601434763496734497372724262563339784935876000855798238770578758685439648962784079970560108155579084501309642748827637508914185109359594199194482645185564012092667031867483502845154031248710271304444469614637209898480555180457542934281034663010333754877122722383638833150539227251261927614566423700719728894940682447062188779839174202410180107220602492153885492960525883367207986334790720351740794033354937056358038759267824172623879840021249411119337443291278104188421640299187629416887970879865709908950167089248690532811763494031380065780953966350497222045251125213509202818505879393908654352368507678956865688384590060178678529121269009641630199545136123760505673583580428982783396845922867200632113456152538405889459444326693771582401194599506276121059651929368058634183186811305844143305002550157672604322389074456695933104332528837012792519146323839306979979973670131988496546104575234620606221295941905049784786199522035182267664713280809579680317228047974252224070575013304203144562862028298425458309775206079771864625140465294576022692747059653366347699191368295407815101898810526383453586106408262795877303093315425578577587363632492648300080556768320801966557181968505268824155216631785469177774428705916740223083357470465014679630255266084359710811388119846288558162341238408241731606999195156183526052766542187307689284796222738259887874514044207259050494630833868192034981613334747862010919483748506829143209399626542182301129351563455021490076997124511625793425303509635132622018176066762119300330619382355876264682233516626697549216403159428776148947285661839869645098092932720425483811832426587748768570094159786617935565907950709402960458287812156393680033200382797523588601658565165889767876080861809493778464494610726029893709219815659111927599944538995905516751390559336365191040840745768606290599245906013064689660788204168659515986566377651939504151208423557990719847521402331698943857898381794559620570379035955242429533388051591240682505762602200076119592586745339192145732656915502962607551257175808837387545135545132379240212869780067311000833540037184355390453897504882695335657215115114678623775616668607320411365806804138100010286764)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1363493085735348636873435792833236007203391248538173734993897987,126968645619210694023519926550752492384733691869500777015742910020148056224131059933190319101559609762022271495,120895461284068984660774472819992566165504387778183168600085774773451484448248752161420909972923996944025627148,120491805527654732074730968342419398863924192340089551122307959137719386022057178835200586707576614823192013325,128656660600579386656065490729694828373159963701528631922813775405936831460932184751929852756648662267326474777,20317609429012212009515675881567711888977273455303043613,4601143073355558255924246928460346305054,570896480361783624690214555511237153,29856945022911246220119567628675629,300738741192617592160517623338928032891162176048,1071090330323868324579932054238973810367112861045606543053689562661090389583070428516958396623542898611993759033960,8139956759090802882737732102197930128257311265400904443480785809037505910558267985039964653892599678458155703396837997,281815158975263118242762268244865985239,8691874035539428374108094148115997763123002853588071771734808158004512991505440665693274614688919917598241080788232923,25962752060549764136457824438627094,71211854104945552653850123145317124139414037396106083407961714210582582695953778803260623657725016386946329428160862595872,20742921019868084735909911950041262851729934520416356762835405077816825619387928941131116727039316306670060305677400284441401,71203832099138997240693507261366253675503639376593483954068005082982411237685247632896409520065379701890170009277454986052,29856964829951874786206165306420038,20743052159595658861055209577497947213646866317017926399625227814178271069780081256141305197515759551278676970571007631928155,11403541431753857740882228730743105168672893142714927989650357410501323774650097950329443635021735326509873790326640070324297719506643814,11403552523786476848229021876748089493515984038875797621588898891400068320525168706497888802904100444013834140208078439982465154308746134,3367343201196612512266693290933,97862656613381228567253379945080342635186689153356477825634163641350786706332566417977677439037929248509876939282920444962890104493794926657495222693496472316927]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 69264822529830942575402955441796601818139736098439864098144466907275573060725065114471707938638599224492733818906841423403317369131423151217259941591671757979425802876594242229501069624079409094550132831705017013098412927838262818094102184854490663539874764101572843048345276866250322776627508626323732391724876425661946888403633986005157282613651739357241163285642027928715209688748333488748139876675141530640477191073258513107869084161728766401672049476239983453453090728083145039358911851081102910431391449642165610690452795783311751498288413427440313554060636814689349104187718389672472730920355803374738344790195777517099730845306049120318526002305041891727732519176057090872514693334162315895751299346158537106328177856178123904898493126647501752776504801790094951046297580782141398248450847555247632500171317244640963860830450423208245464145646998021083318337637375967157791351250132339168866898960572130659726750643444707814767692631577399039736094792953046876429356494487315250028992745921404476974378240451867456943374022160392502313675549134535082038006981999098231059404869149371622460450561068284004295747150851031887982505535784308057811971650474509027121631432332297757431230698277050044472522608275318525766528985280943700065300366334437450201522349026058224110718543409213822793767313375477950673461185957868402872310382585849892452983833870873807960727273665201147803958454683481040209969696856167527727098620758396535314459745480615759030940830529536793897596839140900262390499214396017143789439004380190675125634534989320482945124555594164229102157560260168286398087462157197908422212421667981989076335091959720903699233049262829777762310008929729492097662671281413211242967402804028249890487481217700673803622695892727385034753425778722431252662817346386675667757290181906322765643250564383237720168427459239470873389349226124534888677954970250290446761448976244498565171360412284566596816612526990719055891069822437949791195768915532536497985301052861435134511605813883522212849039495463421411973640300909610722353823936258570822713859326504535604942373236009160932131288487255290030810864457495597423013997246873248667343280697405965418773987627232283615982034532183075979447233799289928319688032889492049697402212621245692831609030090074752428625894149170227395953538575999217518452569264403334908465954797842042327272981191912277335937818421258082362098614452523957452301866947035070491205381820201449978157148445201159185284429416264843623847063622947775372202255225489723623743112223732705730989228453825089184874572381191389453188068023606094484825260082096042402281606344608329089524267187292848200929225431799637397225638484796082120554697999247570321409529592311443678309280604026721280454404001677414783873095953983765035696066346409078812214001082311462283617222224363846214452519369302762337238701)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1272180187259910099149986394638223682294223670227381402,37731153500126742624913580895800179652423951549219074834138452387648554889420762727120285877452971799058791378247,993532060070341154666627701936866565596582547580304884334763737387488124643995854518140053133125675528881176685900,8139014636096234739029014134266810905367204229777857612470384536678314409631963240637542082959750191570976655743757649,1071090330323864223184449909165237631588637088075453239745001314431367795489380683755085248855784277177807797333335,1037271317131921024702841388571471178394427259371173433606816324441303985527730322169207983279043607854147933678936,8690642723121028798509456431939851242166089092185682498392815999254067825183276787457760905470711059305976483884936537,8580824120582029769497996543436169974639903675717666489794091074627578720374415024259393831482015725373168502962236762,5497676998130430757815052287226497498139457362148210499444561733369220125141317661013299421943108033910095111113727389019,980154761518861400133289461784151907284672974226027509094584536636006386922755001760415982397750029128150322097500,5588459220406923637920143195617228384346361081427362888567514601372602268102847234261997891394362879546513582003394293085,379096925812300566582428109576309037936315004670749267280968546240898628859247275445019327974352252878421530012006697714189446494,370973870067805991798506974271202347398903567926484179658398781844566730496535481627519402956469031458214329198643210687346748767,375712319252094493755794303199181250212393572693972147438231144409093671208117361354394359216900910620001863006438578119671655776,5527937738889261717850082590023407793541758601907927962485546022703680839461827518762865578426859649122234601410283023713,8083605564882554998808790951074464600765236228048382282706570089297313658514843316390937808413109178754620517894958434,5659067615510862544668547235476685740285063974200036968996477943153010601517370235677652256523116648374839059362024107364,1071090330323864222717170150491835036984659402519757654488370843063233816268396711252782667610264327603831919717733,8663553843824311616195173447685229373350263380384492463981507315047782722466296198621912549840726832204714217947901286,8497326629963096539883324382148109696661082884020746121889137585507238785807060152987925856532254461917956107755695463,8497326629944741831721177276642591457171824483161539237039299632568735567377117874957981743112107245285124771340725611,8026965180975237934941139830930508155920434102847088203121394417528710433735957686956255431474825264897762775214959980,980154761518861400133289461784273331516510203436461461613542625227841283090702472143584370434528962893416591633774,70980021319674951453297854340834984912630143232847868966696522467501308629419217341100199179686107826223618484329192205679,25962752089563983969351706162408820,37451935249949211945863726801264775120170418,8248601466068532256991327086389265343060121353877958924343125601743114695060258923806099695875468912054265224336879034,572128881535069460508310260115636880945870004521939879601306768430872250631542717481648875134834233876254263173980646384184809,95166523289871552501374887543347690666407486698226599972277647357881841,37731153500126742624913580895678755426015249625218240812205810375773184771560596098842463104418027649113134312946,67572543208079373776438338484380535174118298474105092509967422758304159802813870848642887569231422056925706140971014663669,309093609840018215672338879845540779630090655997539449504674453384725115358493861660141014065288218224308762282405366,67572543208079006807700801104227460600545281017920787947082573844385763640230602713142128417719378076136000429839142202878,1006759051896523383406101256657984111734762391695756541846587200139157525873441329271727605892028692864357034470911]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1121077781223407935085330355936526950757155106406787552328102993444494893461440650204460406990737946668960754263679661374124560479417900354363795219529339809784201515106043496754720966875656081731927691026952181646968088117030023564378298719463201345085691138699991358087597580476009165043573699992726084256964749070162650869226646664850554010867247297166704253980006434517396416357520314018094869204955641691432726661766725255901060357870106467640607713649404777242850468472452790404298633943159418152801966563085675017561555000015235855160497160546385290278134805654573736075071520336786905009590245288102491978187561861983423810368119492635062262675836206762995667336921747220661736391466055297739433736077755296925591201735066185670586445846710339496665686127382062933227321758634941801926108698182665012478577265847278962317015894752419202001407430651360744629204389254396344135510817170288853019007120161681170057401566585334308790042297511437171164438576431378143820603721853041218654579096004376075306105407485329406662971302315585931549981469398587961357677858066292156037666714337841090580601372714789540643072350437074654159534645178270529091400313998030676473369184149426970558774287931332205840462339596005985615452433911363375066012064464552429867074828027189151863247192260053534471402269524230541862477407819283811674159815341599073644307059781086753031073549567367993133236932860764302241746868626043199683840033451944929812196520856988869372511595351376554642835351914937907393104316154626284505067593037522335837627593665506303295315163531981710542750328708686649315059721223382771341833279749115313406976345023106361721756711745202228865977806920598846047486851725907299030725615008385691313252764064771513665802497643970237467642819452342361085532748506388193583787757042202873028236086275174672530225284156760742898753107392325360404647488174292737967765412942778557571802851728222650552850138164348657290982030440195011168486764755878464255981147273620420160736787914952721459816534431345137793787344375884054539709946150411050503646613727568753521289043168610983067406098214160863259884795157351234313053815923795762636069062748208054584645842392641588578346635439090163746501730295859660149673823936675806330573225863488916305729881815137149285578474004066618685485840284217065420339962499870962492446496360551095029202318992806659025588929575752580695568618695607130683886332803072196551559140693668781114945775455387406209770329715640725037737318910652902538745118137214337909566659962637011999672597538493935430710281895257766605388541885408082352825562885704017502731476789191180632991904565617791103376752039567255681936108798449165120407732515392949355744616061364303698693292388273214189801486149089490100779682213132949248184970929102425921423261568263090455554854856880633609158628045996064002661954219465930337032439098798745785148169378923437067880640103474840920431878152471080193236731538274511389355794794694236160829857)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [34401264525766285732600836907085333,3169280052007283877461758488168,4605853698745940261830271105429535573802090129246230751364790502418659511898595256828856433123398251404439148,127005341597066535167705699685077325775786436909327469513722711441578246990148475690119439398409371773007146605,127812653109895040339792708640223660378946827785514704469278342713042443842531622342560085929104136014674374254,3644646609242095474844290690671,69610100987427435173894751233730633203009426498936919599485185324369935258933562099289977395257464583811533150145589915261,35536663516926800193920150494359167,1038482426398829167849090,36711272116292281423747021041899271211822725,309093609473006916969517317021263862947033520646423434556581768355521523601559345849571207260707156157910496852422278,3169281252668782003083959250567,281811264752619217122040870372619071112,91717301461705894771674126523603128642096358928009,2693853041988778158984962551434,8207659805785806542340447495488442216240918155,197679471195780738166527039363599193942356622683788,126764632968600563341,26773998929514030035090420015410832,2814936044283696150659608752770706909015698,2858492187249576273982920702521973240082068,3010985219048204716938787332644640298282645,2415422169053172931736415312792341086496497919438486,1001911597548261607225290861563979396034200,960859507292541320435064824582874571039708229999111834,8533844848983805534306938525,330331980821413756529570886754030071454,1071090330323864222717170150491835036984659402519757654488370843053733788016803459916981017768989216195730286423711,71879657775652450813849499327218908487669950889657802385487314905493229266355123127692534847228387227647450877150206471842,8691662554417304408201620308830180148338606968313073126433588174194652368066201002106621488304810997091510120760848040,1071090330341788469768079270935357721113887532891945060200997652152726728161387173439398883562513142071343639015085,1071090330323864222717170150491835036984659402519757655291913427974768873232929940398221090780559714267754863374001,346273304534305605791719708054071193267,40242836246231619959664590447881909,532374113550425397628695780899532470,2532110859325366652578942297071814888154905263922637347408900306297542265606603426158562514221200805238512986371567759034,162077213350149110595974664905742448052316297066318015868606,71879659007115891579729187814191997898255385172123797879394654830536035465792431359571762814902220250338964544336072650432,8774372136760224264712161125915393720481203549916511305100543575624546593276156035627174310651642477523498489488715458,70971833087706938807595054527437861609176501913572824517729107968630096213598892016517961751064741746757918918006079073987,68034172191032973396683061827285276561822053061236677003797513232833966445864880616890045587601919224430293853888418262727,4671454717468771147471214582872749447019356762417507866199728374289155295098484444537972283787586204208141045122239382361173241546,66674807898900354950767070013155668440503378247063640065653714143998887233798646629310414775027828383122580665445912784597,8665784696443007611333328888143074262495272112540032945059086566542829116307801461285073749104654086466427319018958550,309093760201832277336927802516058239399586869013226608309445228366611416326168826069825758453910091300466529096806103,2414410741082662029201439871600964210905422770581208,1060869473037234960755548880852032622334727672385947570604322068588918478190834940591705992139208771128649907810009,1041729053478947349442271,309096015041242315514020547037588202601391896844150684108321927045829603612507402490958354570772389738357924527451875,4736716620163874959101888202575783833317,1071212344503995057447341833975906868628233018599315140712534884437381938073815750770070783675632640650214058864358,8775354541516768890246720207206953087317102907760787595475021281343560017859668837776509454750486455603814929979780847,35498353562520027586880086553607694312386289,581401256663115333517771218153622882372394180363071736632964132567094488100337973272210863147039006980280979401024962595761906,8774371986123235166484931771859968304954961789368577984435880902475684506140189681991936995061460401213676280831127286,36456596684111089035144513339661669923663607,8774371986013095712499057872829112622978332540202396727122608159842599777867870429289433630313411889724504180044967675,294762136014954526401039241988102762904829406984,8774371986013095712499057872830107330285540407133729644604038608040500487986157003106912332328892097509397891792350994,265865153628379812347816240417312321300,71879662700903629101798948301598840462257674807845054098277597272886628350970654304085058748592557036917404114227105476375,8774371986013095717694045358871009130706928917462626293336781662130026773079866403512497181474007647807826074081013531,471367084538312063691971962194904585228525490448994454994144802625742956506923,8774371986013095712499057872829112622978329825441854707214841130005692502724007737254793859073950479533237113398079409,2967424424514961720572660952206643135918002,2308629783948007657686096020698923003031475,71879655309419280079034214220670831008717200641621837588828588037686485481322768836624999795341228079173716376120870416383]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 68518368365633552052724187361593760220775323137245277102497022591217985902729937978965454328717257194119210244853350687820948959312183410877196535649492513443391918242794633921022993337978525603168858960179945762771879953805523180384122345824658586920662113076299985487950917832661303448967018661714502160265265589254766107598550624161165543465436743856644988363397326235519082448544167722522181985483214338609560210316726944533143277200244768720282251564015186000106261022273830786655569505910635545173424156955129657961200804040596573912189821384455110467453054001887121395094327264966463028546343330851688524897085545642839354581489612036682439171472394090269630099851139129360725481231735351363389566804835848484635030688630057994647311929873924162027728718624659274121894270256965364782138334370807861513032179718010943639359067017793376281347414615389541191037860351466417055501066776630345264212408778277270192074172456818896158760635523268272312026104905520962682723126785294321189622078297043682093145059477751609854157680659489402122717311058670196988466003904897040232961551503432726806522733308569878091191541029470733772013981660828868845142683454736435215678066190079277715785129944634867398855077101951556608345807082862080844091235971906754179120967253457207315988155613349198474340475686550630248564822362120105536963580387670000835888317820459533886884846161445317530544154106999396130076486405155212949059531877592206985122530573485797345163556537156911061483547750635576685156689066732380914044831322397339403039598615641907616466420897566819944964320763715461228971328312757203951517675200387817384583947791259912880955962162023661199182778642209094163978133339169946634140246009916222106805091475792199522539531018344549590652736405082989277227227238246239903881042700949772532416606005563318871266652787796271077560137620111307446093037377603551982930489004291251036727496892117263156036346085008880621789835378852980444052965585965293586554535385864890984749273005692689912074741085992666479836956625710938938847876718909213701710810607391192426860443305064942134150978881460733816622840265964742740497816320460973688689503257564679279520175974169871817522734792680061597163819850371452581640948087080169207160453296580218712856524331685810912558273028321062754365759666490440514272131763451842409723781014908561643671193058197580914993506307569532139043802945307741563173677169554880262392840490912782649670437378935184635693516657774387045603405165818407573299301802307364934304286109466974137763461988861811489346756576304935981773918675568226199458968422881757773745777602192132241485719164224600374536381076122536503885081787997217910886532281442635015419776912994153913034253669768240279372808848039314101802936832797258804873838100026495131980894054616176510098061324193469651257249217211091371459901845033320324455562065212446998030163843133803022492679692670908763339721583729822075610129751315649357573700092708826848281912998837158810724775528811466638554154578275085015841469311750616543862654003432)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1071090330323864222717170150491835036984659402519757654488370843057753185128405825309518849487578266280122172682281,36456599342566912236654120942869199877943342,2463369306480566308064050690065254643234271467253807,8359164087264713814927326524445067413210309319419363791356349332102383632702257270232099056765020110414388225995026480,5497676998130430746614141192084984189995062576246070284778492355668463475004844894003611095354695922698410297269990567985,68258453331945841901824326678507708115609113333940978184443795419145368539127083578672181582849113483104966818373965033522,1047341867729101254972416213666721849129085521010532611187762979104293106792681709760832832673180218493383462727731,366235172886639123515642545520595457041592610473860258119234995313747961725783498543356374049324729680505779565062817368487604276,8415808078533438019402815682831220526476785493669052994120846410269919131221847086524576224748078695652775610783215669,309093609840018211844383096796508048123564970827933065358396397803958883784877828847979109304248417425638982510817334,8579824580418442772571886516852267148576210187259076266000316371883875047336190159675630363083272537408063648695431223,8332330728997295148836302391705626455602591500501320475762689029700232767358576075316097304590982116466441203696644152,309093760201832277336927802516058239399586869013226608309445228366611416326168826069825758453910091300466529096806457,8774371986013095714139762931098614753601612798396491574640090950302200196067192909042210777293521681637164737840132154,68477996388829160810531540233690962869726552950068545199161823349051693172660318751096003090774930153832529001971074576445,68470278517257658590713112407596824219742707165866270238929628894104672399061556384904163944363315822928781868201519722558,18217787571679392034493577969060281475863831617741942398535486304046632973204068694499869161062844025049019781928455280446315677184274495,309096014802711740216826576417431157163133149668473560296521107365944087246832936093931483604948540678421439754383424,2967432401262328458466435182585465026752578,29856964829951874786206165037920323,40242836246231324685605836648919109,1071095265986645996276817124790843487694079235549748078297730328002308914434837185797588425368533474954166818418803,8774371986013095712499057872829112622978329825994021402880339604218881613750493892240859372891698293982902559155794061,71879740273602924514790350036459118163361355275362120778399371010660368670370831107837600425917601533831338559065695563935,93546855033423904722524207499789850928455645147460,588838136294762742389082374915818214256136011239776447138918518906670875942587957732901129743733970710188028957604154586542574,71879655309419280076792282094216090607438477930019673748019068488720421504810676615243995376927941925695461094145027846641,801575331479704944243409133064891497721480473814168430658109730123616509411244891431377938821353051296216754754206241607372497545471411207415511936499777145929839103]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 44089781717857779879162711379206800150458717785883052595433888211469044818585174959297523329869705038412213369155544498467562854578870452787395905291564245035622223916400492141113922578329946491773278603547936145775206980586287357222399089605704548902137050873729585254676917586189837833508275325058646710881741042617094789949804107511392546881949038715347986433396017293037117637461618620744554759357983138418290541777971063525408876087918662935344767672920942832784668788159439569492503750454090751433862925688210741918705940143977708530645867085657620409726203785163210255795916172189569306599899517078660814281382551130227328769428251043229568247422787624565219028182833213780758196488557966222828327219805665498151901264162348020726787387354168531582112397410599045428535975465941130840669404030234100045881313170117041398230067523266722640905373984996836645124682423175018979592462877540184731903717243170916839680360815807538188219374425352928608639309315222076987364649432025978126857636308794115745422655224904598094221844200852575686419588558973830742664921547495678625545502790928751306686042177750381910232044328202518826114215449100010399559340043954976535824050669858468213753819856507294423608280347636939398456572509917594603338105196752995188881759275855482005659349255592458532266144200436053030542224863673932596900670437606828141067167553137623519449367776653085141397959211709531869514134155215785469712805033829721720353266533970938105885170949411624901554596801371910044056582417388143861186536822571204936554693778836542669556509464131703152112935970868427808963647010760084493824617213801438610821696110004458448487300115056175179710621257564331710012174431824206266393925052108318793706843208499777953681810542176065756494578340220135143579455292140688708221412270198809354376191584836093797111189545719260134002817276200595996981392326127509188632878159384335696352481949261482335779214929698618838583093710808456997266294105452758090245133840735477407110447876676527141325444586348491269340735205571213308889943640709687043306232947383768803081648830099571439356331613942205660681026343313601297353618985947684899550502748940936756530517674087658665297645620560824436470777386308751358141553012015578740797557197436907220990541682364756170089619854942523143740326164244305980759594534244063509818078666245556296287542495334512051226880048817635093431656680374300161903735928295730015159534711104504556482326875970129203255084419523624559188464329371618295720539467893111593158726889485644157118934766626983885340605047221234142557640153562700272037791199016870150736327882141717056262101382370738340852540544067365982554191153735265952888873089982300659210413875953559800958887756163795274606774284457468559029403069619433537321281510258348244807274065205523024917650363730802323340065200094691293795970683549779684540101)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [130748331338362331874654559386210331663166430971650104307662456427457705123924882896889709677085096893464294026,37731153500122914669130528381623759635386650080550699998358838216562941731524707675926764064075322003963986948749,1037271317134167058091226120867689171955698594240813735582170115418362994492990268755260491368106330294782525551255,8497327081323677926892323621145474333872411156023558123940531118266370635266399911059591134424192235915805993121985184,162028362063821177297879331993942854524239632037140899148450,921533980321584991876333529539630985270721203238913887123337786022,40242836246231324685605844165341865,2532094848802872663814285627410528984539867110869927485490191285038652251891996552545449408565079488813781198152306635441,70971833088759251016578083098681184895642586652096867652319255386947871675241757518216384704642659939370119226013817877171,2463369128041936947980657567993384751357484322632374,4605853698745472982071597702834931596116534433660974120893412868143545323855531531698176799968656588030456504,290802512384164065991721669342482283170977919675,38803245693227757678422256947869334532698839,25962752089563983807204523095143147,4605853698745472982071598127801177843615912198779416020156833865915781873222714865971341657757089820034839367,578212478047348017252301833633575752,2836744688254027244855198807829344337867593,23417018484318924731353970279741602692564366154,8589247504806682855256208203,2853078241866232291101440788986069212017484,38313243082525698025324901408893797280101199,309093609473020357625354632263715904867201882176427046322236907750379127670576302788108683561903626365959272340239185,23060206526582506900396989379628416297422631762,2592645887387374839719173521853016764789376480296488052599331194543616759594580612567754679587194751072901414891624182611,409419840626840793214273763126930032304797190025587301572904218455678337437631590282069,8747283257500203060253719285846544985990211229168093270462996274548922326573338722962500639745831638592925036355629910,37731153500122914669130528381623759635386650080550699998358916049563923857978269665353067287228757788204271252312,570911791224741243513593725497488218,8664785607639986316913909369240303108401058236398160657556490004398700142178258999022553266094384551066913712124310366,70971833086654718287036247876117072510255141955246615266675172726352073047071198388838682365884918523604382817452417987425,309094812348864558830757492485751982262113559185188113362427425693166198423507355129723004396745688057183968337965924,8358188295563679027186659229442971342238895274293889291265771772145388855553215178343750771560925145602650830176105321,4605889540950461313625725685057305371801131594230664624898791061264139228723249011751126209008237960103048186,37731300335554755716645201719452146272230659039778297837178977168190375440247605466898025517316188765591017993212,8136552010708960080250290911208037874508604260761737309185195160361368137027006119332547066291711833494229509281526781,2308629783948007657686391240668293463553022,5706786794583633061632604174340551650937707762195417441489112904082669919580691160912298161521044462506193919]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 98824906394514925075279373273288180770658191944145221002816618143120592520861284596151292528306626827693371785589190370382480519899742279614711799756643232929818381978667158290996777938138303477325797439092456755600942195908535915997891831754009990859246898235419548054642470073594946317637153328089129650719903437772579397747838059336469894115079932801746892514959254431439796272474596435226476596699220747231425904055020951912197890870692336898659277628792057118660077961310765534574193249776140969120663089175894412678658334076845659793950448685481043200204038515109559947974958646588025316781063152935579210076648713816447496881525478754161583062296508175737567535598861422779799804564827143370681041923939202399052659074264479417990732420246813196334338218169010863653000916128861410225844985298636588832634401982452102131363052286170705424530683845555537216249767975486609551502557890266600232496573009662750264274205560546964856585029176848074555068054621327150171412548264469667842514525111322050305195536913619092804861447213678956387005630143791187622998261751347075549492390105495493084496201329945372085931703897104505025765909227112775100309786105433800715532441579552251689132698054639720205911155820663635512973309342010033444002216018769328815581681616593485370410815084896662737294731465994560126721172519921671634164517030846651929347818770683820893130016467655195759104597036513946426489744880804582524548531218838650465948067641758159620364694735287528849324142037795001804499214555768643296009785033948723781999349935813544103113768689426225577350719173538779885092648548848769553279107904412140971402373065585157780753903376155557999563103097440736457661649722140117443095601829750363815831034352128001591922238268361119157051019279281238216700651792128646473304849165382240802361587293281129982155663873374958089378707617316810629794825000729265285260683142521232887119361965950624578485600919818028663242692384946606453401768029524322608214948161369834983190343928296278270414702216697617522533761704866282787148121755076750306496920642983737407461124415029583723511039144469870239152455076406924304724723115406607852926678340292404788434273958125036396993374011247891031105746459173741306931129177548332588763631661829141117219961071160709169082283515544146640033396014723396899691462322090538830143390380256667703782052682874668014461905009157404280163895529050288872565267591145909561509239721376364576993076941593609163347321170280815974897178738161701513032964941951685362300909337623334043915632239328853495538699398776070531729503689673686626882735816638010976607015033247415954149781786550534809281961217051641015461513275856352683482689976920605296890074220110765161016702796796028400145786688553112524050245402506804362914097276488036019170196458365596743399810259134013097450688214607465965953710667269113870998938530943347156895651870609589295843593574952743926703534504180627309990655837263911231615235267649442900583964371225106163844056)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [66674807898900354950767070013147519798242686930666630345539108279903301590264760777236365714474080765049712385071092184074,4722653366777495269352516043917138965519,309093609473006916969517288502261838933087437460006139056606728831638411115612947649534521737153841083166308742312976,309093609473006916969517288502261838933091960809455694604457105890191352166774927531633944172700937640675796079195155,1037271317149845271286470750341591267919677704187665254062812662162662918199736811853521617985772472747683775362068,66682525770471857181785041635689947049852344827431965446899470256684302778244737526355562317185426850288370471921734759446,70296009876373793168292362914511118481384713051975335160499158631069475277402901204015181142687648908009863036338457130167,281811183622980802515359174583613928680,45284876073451485238292872681126569934378747991275808484288634232474596299283275007115030734881979614387001215419751919105412,8663553843585781040897979477065072327912004633208815340169706495367897206100621732224885678874902983144777733174834565,8664785156279373567189906792550588197082951800595872682023502755301548834248177593099063653327706274807623240908912010,66674807898900354950767070013147519798242686930666630345539108279903379414496197829151308601589580490762367553651039384971,169926008843412544405230615427047861791545536491152123720911058893147571426407393957039996842268030249927296189262247065980876172,20742921001393132861966627859747053441350773497455093779870856744819812963654008874500486296428931288438055411297014455055757,169926008843412544405230615427047861791543049753531027895097277875161968294251024230579146935169705594811572642470860449357346190,20742921001393132861966627859747053441350469940603010836845927801669996053577660239534437867506150366049974086312750328427919,2532094848802872663814285627410528984539852287671265971294663497244973486336241731855001286933297027539862973182684280208,2532094848802872663814285627410528984539889342951061050199712610667800861657219203070909076125007434504327041700631524753,2532094848802872663814285627410528984539889342951061050199712610667782901628750440039840189903383468264072418737392825746,2532094848802872663814285627410528984539889342951061225444302662519934077051807269545283444878677541408389131813517374867,169926008843412544405230615427047861791543049753456920957985395510090481055753658980473236954772153185222253127568099472027268500,1067908091873943697460278077868761570764279644233160441424441645246121840738543566353145075666092670133092065850773,8248601465829956880783882786772940954157266135557704917316715402507390921613347580643345048689715455696339976587425174,557337734059560475369258629552546699234111335862245050097332898959375199584832235613714791376052161560025489720169875856536983,8139963673200166564800892246925059937292137405951802580685919852582518744512430044659396642454564474290168177656706456,671103149185843596998796532233952546436691579384423436732582738504249572546278479453331731891111758423410686107432346,671103149185843596998796532234947253684617515570750894482847911366807970526540864765894240604920655776154673087624603,8414828679470996094881999117957198654735576296619629092491753484816283100413317025780423798213350076302445937736922524,674797087266755579424947692244335717478843741127357030107968063873456006942618728260714328066316116617480294461715869,8304979715248758314896073107530009385455255588000416076359164516940169564878214117398869371985465665011779399512602014,309093609473049474307002943718453151616849271620718330233443713495911644013252320514909558396963787244756993262597535,1027200766536986827354371537099035906617062647045758972744592989381759262867064022718069242605763708757861371852192,8469006437991056422850445582920086545442056599229554737500744980890010770479730696619818966255565992789316780389676450,37731153500122914669130528381623759635387202247248009595270642797168700694595342582233236037895666650082690839971,70981927391724830472157986084209970572000153641227559082191381332329557828734187238305837758441489558456776069955260102052,20742921001393132861966627859747053441350469940606629670931910067576095277430798700484694431647781316034494226228552398910885,37731153500122914669130528381623759635386870963423365656954964044165370911582493891725592835087572975425821980070,68026454319461471174626256557730999359163169620589813462654689057261006116362351812856296230587685254581717054124143523240,37731153500122914669130528381623759635387202247248009595270642808861249043795767520951409200769013305054893028777,309093609473006916969517288502261838933087437459871334386556387397603972410050933410234682915680687423208896382219692,4605853698745472982071597702834931596116588356848933220977788554818713899192883711479511876211730019849975213,546200026307791707756683837547704482187204091336021035790656375028967846609487795825911969148222821229935022350606767187146159,570245937188548575606680865869979780584595669344837296249119465977462826324343425137166533120101919101049868534989563975808432,8304952660038204760337287820713534372292708362541830585231081234339718614256095075006456757361905346855471517268030897,37731153500122914669130528381623759635387202247248009595270642797168789930244573562859099824673296180577313076658,309093609473006916969517288502261838933091960809455694604457105794409284736434321554553109952769514668643337860396469,1057713086870111415338581935484666221145137332660869338211950285039411236455904059807947622874252814074235928556983,1057713031772384468651111669012522973276727514802058999131072837850239748023734799023207814438968295458209951495609,359574915797112687895976038938664187322,8497326630054836484523594771155833520387994872623117812551869464477081774934349919880430435456800838114254677774284219,69610099754611784423046008458060393347258296024638446834486404379859870887884857419685028464202561696665131336201578591676,362233777743949010906398364196523881917,4474988635739087178220910505353267706832125192020279414537348232449995322225381913266504051280329112138032259058879519404117308863,8664553383749368037824089503648975153975698121667405563963481198111600879138846596808649147273646171109882587441640896,203956035328194851039927957527653264528616019267424020449904383486593001693068322297819842771098019404650594948292804770140638600244184069579,4717485366536225698895061295068570276655133239762613480372402135654085474748704300772503828012392677484250156649374674221650785769,11630811632073368033059069804889837660483778876661890061093848936015917170878691660874481830258482822580531899870122051872342128449402355,122858696099356485874713335506371152586826247408911217242005150819966690430180495157128845854386264531716388345,309093609473006916969517288502261838933087437459871334386556215731160612211053048776689623495426301574572370647168511]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 8719443180201677578191293171946028163955377483175307318547295087079388157291218472915948429648099350529931642252302060509584532223224448288592851517176496936348660797342533095914141525189593209221486001137346582859067538229305610462990990293767182345586644460705370619593465179620516652974416130622549694458824028012892566371927564879399638935844160581027506783252277873044849967425580506214710314361120130914871626857294997934159999913074244354012032268785054371294920976908571177665697195510889619698087740136977773221687287212939072989869880395446708835280679297519322201819470362537332471757642423179020690972686625793957144582751083889248147010261271751414322988245297364136612220062914995871287647796237417133563647998470082078671298287012368355920177831182600321519187223403429505425753937920107948815767263499101973804241778726873857441593270475786603250799969546547514901479548876816857427237632905174385457743622807207571812130381071147098629352086189637156957691700867470079929025541410024785882993938610818619292594978603996170535377690702780441704048129408822376809249181696033925585691395569957819564356376650331197880660452132778844464898450304265929862942607861342348931624995918330941480568283604592561384585340150340130998077138525097149235289271473561943794038319621926889502779759298076514639536035744702894302330831516380791899579186905369305749995897938092648819122485465116442107921340804034973357636640408168815880430403205908450482238545128011781765475014592603609002581751819828924902507182952818044755899532112730340825667446703239858003047840313503605534580637043805380398859908926183937219912910055820711304418278892310435047342577148211715641649919731737731148807655244789744505766772518027477391950298285008320414345309586873314825481926227012112171377010062065316733419827760823343714246750441424353912772821243825330850677527273081095840951909295450496036552071107079497273750566442247297953612144416987644133105972979406052233905874207882535215063544186884314270801350386181835924362439085438385931423934482029152825412891112989735025385797570632697387452655910429027286330959935038320185432030688081463044027027382201323794827956575887204254910852429444947537629570390922761995213511436914138323182589411545832965720557622979240191851546482223165076663603528909866317236596791223136336708526996649508888387076974899474507438506540868359711403482703262851644141895465491246673853308761083247015357910321472929901929820649071898878198165240788650041459442101008752829913354449524831743584660727095552766257593506712328563687040725927010837204421204335717534866739686265296663988392319469199562072192708272660037990006723476706293397817009698270064315723140709575121803422226783516553788688415102286928074108762666597949710435949493157935569567003575030455471449096421408035921765409102398096755050253983782211074937017795121439810937001259632999390789572465393901488871831660950056513068139393992797607584422625443815160899394759148301486172082880679816225960942502525339974732757804922898247735571474297595074908947462270590085350068364473697842387825825324646088493610)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [562238000335140744881786828959342235854069144734005629991871688005803872540958434092001383051754358290390]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 471 s19 13824 (Replay.Compact.unpack 471 13824 595712931146094727867817219040593986156890220122556403827830969853988574334254754092520481790093039213584393771031481819107574772479748094405810032809957535027518272658111526982982868177639099853370660769542695653564875375535131163750766409896811396772400781527126925470532731090554923814424233568138816961413669931500911638800009840356100990868657825150651776974536609725167488086955869564047039423711397053301056511972429085852682628826091907153292745237965888106772993318070603575672237410207614813501739553556559225518561521503183494051592957479414488073061274290937675079588112830427051397555988758143048865983076115036306037411008244016263208021538420273853798978742707683207307632162740682140076892606742676110911467420925853135425495461199272779306533222796717142841572499990494799640586360181030222414693647546580436281695978962168901425410714993977310571333217304359071034030393278192710407060385829251104823966538057130120924364350868877957970840124927835676809590743288623448444303968455367514081584770299905197225747365876148611812455905568257328251669643380681166431826356520770447756681986271860337832905811830963665565367673623666681379204228614486644862790457982139578827440033100269602052619061535580867600511532654764475232078058165427141045560032605003971063132853381057335999589346276805357814130587639650898445965124883285896851675146987993426339124149917970907416302598539010803467712714051319347685185039791397262482323217176988160425839955618746637193076681133978969330564429514284511365566637496277806643626433280465525366083032909232696192014677090799748470232012615762126077306847551016525893418507194209541607075744669907351099705976771047999234158380725375648469128097212372538446159275419587777344717144979599332108879121810186720744406272478329594758542896286448684725003345246208023162759524688486969349261514810486428978664910643828972743957105257083895990343037906671719048808847013009968605035026127089471675732286605197146204561895725808223828882072637580317311289979264882604748724553004207895054343560511483192316887404668741006036985367321826751495202223271067278281743833552401276712087389172309249668745111393084172416892019670818923438802272013481755264387016298182999717534912567888208419989312096893372980038867343965378544687932085517099856860236789073785809788873648183437087967341201365869515848033071707446763913728940018959414249027217929121968743204916803054275250554215621896012776319498120430604322988234470623572667298770810338274011311437035194540430969756203477483294894013905582122817579736479624287623587177724644669916346332266357718373542301922786432971214441597609528080266954364)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203497494831025723545393710417767550904036897109988868712 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14294
  rw [show get s20 14294 = 3618503004345730155203497494831025723545393710417767550904036897109988868712 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203497494831025723545393710417767550904036897109988868712)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b50 : f 50 = false)
    (b51 : f 51 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b69 : f 69 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203497494831025723545393710417767550904036897109988868712 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203497494831025723545393710417767550904036897109988868712 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=65 ∨ z.val=99 ∨ z.val=100 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=131 ∨ z.val=138 ∨ z.val=155 ∨ z.val=156 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b23,b26,b32,b49,b50,b51,b60,b61,b65,b69,b77,b78,b84,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
    exact eq.mpr (j4.mpr trivial)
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
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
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
    exact eq.mpr (j12.mpr trivial)
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
    exact eq.mpr (j9.mpr trivial)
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
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b23 b26 b32 b49 b50 b51 b60 b61 b65 b69 b77 b78 b84 b86 b90 b102 b113 b125
