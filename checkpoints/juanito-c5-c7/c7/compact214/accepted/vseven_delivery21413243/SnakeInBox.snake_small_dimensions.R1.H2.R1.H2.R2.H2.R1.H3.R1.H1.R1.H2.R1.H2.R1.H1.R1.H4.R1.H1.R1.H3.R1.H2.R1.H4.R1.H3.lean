import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 103915996946589)) (leaf 57432909)) (.fork (.fork (leaf 4489613) (leaf 140200686117039)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407707) (leaf 132503030833297)) (leaf 51272843340)) (.fork (.fork (leaf 54680061) (leaf 1119161876109595754168954421316)) (leaf 70926084087889)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 124801482776611)) (leaf 40266702889)) (.fork (.fork (leaf 5021748) (leaf 871577491081897872010833952800)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4440523) (leaf 136905775325399)) (leaf 452503003883)) (.fork (.fork (leaf 56007327) (leaf 1247920940039705221737177612408)) (leaf 89619258433539))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(monoC true 26 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 113812943986823)) (leaf 58219437)) (.fork (.fork (leaf 4522395) (leaf 688339999733990169691568619526)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4424129) (leaf 134702322327605)) (leaf 437468783299)) (.fork (.fork (leaf 55401045) (leaf 1158785629363652716749034520660)) (leaf 80823433846787)))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 125909316690019)) (leaf 45099130993)) (.fork (.fork (leaf 53926305) (leaf 1010224360840251973481186525208)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4456927) (leaf 138005018534011)) (leaf 458812007165)) (.fork (leaf 56695539) (leaf 98416693764227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 106115691372719)) (leaf 57826173)) (.fork (.fork (leaf 4489725) (leaf 140204578857083)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4407799) (leaf 132507057823917)) (leaf 53823291506)) (.fork (.fork (leaf 55040553) (leaf 1143923699357457876775989264462)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 124806583574659)) (leaf 42951385169)) (.fork (.fork (leaf 53385567) (leaf 990414902064831194602836918288)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4456847) (leaf 138003407855771)) (leaf 455590388467)) (.fork (leaf 56335047) (leaf 95118829920301))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 119311441272983)) (leaf 58384737)) (.fork (.fork (leaf 4538777) (leaf 822053845287149898848545570828)) (leaf 25840603766799))) (.fork (.fork (.fork (leaf 4424189) (leaf 136903762026649)) (leaf 443777786579)) (.fork (.fork (leaf 55777923) (leaf 1228113899115955196763739390064)) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 130303738880045)) (leaf 48051224604)) (.fork (.fork (leaf 54319569) (leaf 1059748007188411278803332268172)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4473267) (leaf 139104933028021)) (leaf 464315605771)) (.fork (leaf 57056031) (leaf 100617059360903))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(endC h 47 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 106113677893785)) (leaf 57629541)) (.fork (.fork (leaf 4489665) (leaf 140204577906811)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4407759) (leaf 132505178595529)) (leaf 52212482138)) (.fork (.fork (leaf 54860307) (leaf 1129071441200555326253214793800)) (leaf 70926889525345)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 124802288115811)) (leaf 42414448713)) (.fork (.fork (leaf 53002939) (leaf 965653078595662189055595044870)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4440549) (leaf 138001260109979)) (leaf 454113813233)) (.fork (.fork (leaf 56171187) (leaf 2832537685053138941085243776625896084418019386)) (leaf 94018647187587))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,(monoC true 27 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 118209782161559)) (leaf 58384717)) (.fork (.fork (leaf 4522493) (leaf 767577834835439091427274178582)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4424157) (leaf 134706081079523)) (leaf 440690401997)) (.fork (.fork (leaf 55597677) (leaf 1183547452611514839356069363806)) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 129207851311203)) (leaf 46574649350)) (.fork (.fork (leaf 54122937) (leaf 1030033819615609698666218127392)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4473219) (leaf 139100905971885)) (leaf 461496689413)) (.fork (leaf 56875785) (leaf 99516876496949))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 107213323526147)) (leaf 58022805)) (.fork (.fork (leaf 4506029) (leaf 7194383321030331514884)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4424089) (leaf 133605898084451)) (leaf 434381398715)) (.fork (.fork (leaf 55220799) (leaf 1143928535577249675705230868558)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 124808731320451)) (leaf 43488321625)) (.fork (.fork (leaf 53598585) (leaf 1005271996146404660473263865878)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4456865) (leaf 138004481663099)) (leaf 457201197817)) (.fork (leaf 56498907) (leaf 97318390046765))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 120409073868827)) (leaf 38118957065)) (.fork (.fork (leaf 4563499) (leaf 836910939368709852820780105746)) (leaf 35737953542185))) (.fork (.fork (.fork (leaf 4440477) (leaf 136905372803273)) (leaf 450892194535)) (.fork (.fork (leaf 55941783) (leaf 1242968575345848894931856703606)) (leaf 86322065875085)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 131403384741935)) (leaf 50064736314)) (.fork (.fork (leaf 54499815) (leaf 1084509830141125496230477217846)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4473305) (leaf 139105067163771)) (leaf 464852542219)) (.fork (leaf 57236277) (leaf 102814740209691))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 105015105904687)) (leaf 57465681)) (.fork (.fork (leaf 4489627) (leaf 140203907735727)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407735) (leaf 132505178546321)) (leaf 51809779796)) (.fork (.fork (leaf 54712833) (leaf 1119166712108040132263515553860)) (leaf 70926621089889)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 124801482793059)) (leaf 41206341687)) (.fork (.fork (leaf 5218508) (leaf 935920755438411884356153589818)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4440541) (leaf 137997233135739)) (leaf 452771472107)) (.fork (.fork (leaf 56138415) (leaf 1257824460501553204927940493436)) (leaf 89620063739907))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,(monoC true 26 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 117110136316053)) (leaf 58384657)) (.fork (.fork (leaf 4522461) (leaf 747749031476021552104815771662)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4424137) (leaf 134705544192197)) (leaf 440421933773)) (.fork (.fork (leaf 55433817) (leaf 1178586625400023222798062420060)) (leaf 85214231748619)))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 128108474212521)) (leaf 45636067449)) (.fork (.fork (leaf 53959077) (leaf 1015176725534081272640691126410)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4456953) (leaf 138005152948451)) (leaf 460154348287)) (.fork (leaf 56728311) (leaf 99513654517813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(endC h 7 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 107211712913411)) (leaf 57990033)) (.fork (.fork (leaf 4506001) (leaf 140204713140347)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4424077) (leaf 132507191877839)) (leaf 54494462076)) (.fork (.fork (leaf 55073325) (leaf 1143928535577245169356555534414)) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 124807926014083)) (leaf 43219853397)) (.fork (.fork (leaf 53565813) (leaf 990414902064898750246649135120)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4456855) (leaf 138003676356763)) (leaf 455858856691)) (.fork (leaf 56367819) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 120406926319643)) (leaf 58399683)) (.fork (.fork (leaf 4555249) (leaf 822053845287203943693542785036)) (leaf 34638307647519))) (.fork (.fork (.fork (leaf 4440451) (leaf 136904835899593)) (leaf 445120127705)) (.fork (.fork (leaf 55810695) (leaf 1228113899115955198964373258352)) (leaf 86322065793051)))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 130307497681093)) (leaf 48856629288)) (.fork (.fork (leaf 54352341) (leaf 1079557465668652625655670014100)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4473285) (leaf 139105066770555)) (leaf 464584073995)) (.fork (leaf 57088803) (leaf 101716972740661))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 106115288703129)) (leaf 57662313)) (.fork (.fork (leaf 4489695) (leaf 140204578660475)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4407775) (leaf 132506789388457)) (leaf 53286355050)) (.fork (.fork (leaf 54893079) (leaf 1129071441495734758279360872520)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124805778268291)) (leaf 42686259806)) (.fork (.fork (leaf 53188935) (leaf 985462537371051437238592258062)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4440573) (leaf 138001528610971)) (leaf 455321920243)) (.fork (leaf 56302275) (leaf 95117218521101))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 119311039013063)) (leaf 58384725)) (.fork (.fork (leaf 4538755) (leaf 817101480593356630685620125706)) (leaf 14844279480323))) (.fork (.fork (.fork (leaf 4424177) (leaf 136901614280857)) (leaf 443509318355)) (.fork (.fork (leaf 55630449) (leaf 1198399711211152762293703704676)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 129207986053219)) (leaf 47245819920)) (.fork (.fork (leaf 54155709) (leaf 1049843277800734667185862017064)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4473241) (leaf 139104396091565)) (leaf 462973264647)) (.fork (leaf 56908557) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 113811198697607)) (leaf 58186665)) (.fork (.fork (leaf 4506097) (leaf 653673446877058986333161201670)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4424109) (leaf 133606435217507)) (leaf 435992208065)) (.fork (.fork (leaf 55253571) (leaf 1158785629216065251710269030484)) (leaf 80814775779332)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 125908377215173)) (leaf 44025258081)) (.fork (.fork (leaf 53762445) (leaf 1010224359954776731096469012504)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4456897) (leaf 138004750229731)) (leaf 458543538941)) (.fork (leaf 56531679) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 121506840682651)) (leaf 38655893521)) (.fork (.fork (leaf 5014110) (leaf 846815668756404478836625424406)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4440501) (leaf 136905641074869)) (leaf 451160662759)) (.fork (.fork (leaf 55974555) (leaf 1247920940039696207939779362936)) (leaf 88521223381137)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 131403384971311)) (leaf 50601672770)) (.fork (.fork (leaf 54532587) (leaf 1109271653573446052925511303232)) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 4473317) (leaf 139105067229307)) (leaf 467537224469)) (.fork (leaf 57269049) (leaf 102814874558491))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 105015105871919)) (leaf 57449295)) (.fork (.fork (leaf 4489617) (leaf 140203773255855)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4407731) (leaf 132503030849709)) (leaf 51407077454)) (.fork (.fork (leaf 54696447) (leaf 1119166711812874212685653246020)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 124801482776643)) (leaf 40669405231)) (.fork (.fork (leaf 5021876) (leaf 911196408632676376074215096368)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4440533) (leaf 136905775554777)) (leaf 452637237995)) (.fork (.fork (leaf 56122029) (leaf 1252872095844639916863203786938)) (leaf 89619526868995))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 114909770817677)) (leaf 58383297)) (.fork (.fork (leaf 4522433) (leaf 708149458509379421723259224078)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4424133) (leaf 134705544077493)) (leaf 437603017411)) (.fork (.fork (leaf 55417431) (leaf 1168690358751333830316596461656)) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 127008827564131)) (leaf 45501833335)) (.fork (.fork (leaf 53942691) (leaf 1010224360840251973481320742936)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4456945) (leaf 138005018599603)) (leaf 460020114175)) (.fork (leaf 56711925) (leaf 99509627953203))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 107211444477955)) (leaf 57842559)) (.fork (.fork (leaf 4497955) (leaf 140204578889919)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4407803) (leaf 132507191861423)) (leaf 54225993848)) (.fork (.fork (leaf 55056939) (leaf 1143928535060736335292688089166)) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 124807791796355)) (leaf 43085619283)) (.fork (.fork (leaf 53401953) (leaf 990414902064898750246514917392)) (leaf 53332287348809))) (.fork (.fork (.fork (leaf 4456849) (leaf 138003542139035)) (leaf 455724622579)) (.fork (leaf 56351433) (leaf 96216999387271))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 120406926254107)) (leaf 58384753)) (.fork (.fork (leaf 4555235) (leaf 822053845287203942044074016780)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4432411) (leaf 136904835899561)) (leaf 444985893593)) (.fork (.fork (leaf 55794309) (leaf 1228113899115955198962762645616)) (leaf 85222285795459)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 130303739076653)) (leaf 48453926946)) (.fork (.fork (leaf 54335955) (leaf 1074605100974805312646807699506)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4473269) (leaf 139105066262651)) (leaf 464449839883)) (.fork (leaf 57072417) (leaf 100617059377319))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 106114751783085)) (leaf 57645927)) (.fork (.fork (leaf 4489675) (leaf 140204578398331)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4407763) (leaf 132506789224649)) (leaf 52883652708)) (.fork (.fork (leaf 54876693) (leaf 1129071441495734758279226654792)) (leaf 70926889590881)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 124805644050563)) (leaf 42548682827)) (.fork (.fork (leaf 53008689) (leaf 980510172086854270676569718796)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4440565) (leaf 138001394393243)) (leaf 454248047345)) (.fork (leaf 56187573) (leaf 95111849812011))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 119311039013061)) (leaf 58384719)) (.fork (.fork (leaf 4530727) (leaf 792339655980340863884071403552)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4424165) (leaf 135804116164759)) (leaf 443375084243)) (.fork (.fork (leaf 55614063) (leaf 1193447346517305449837751713954)) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 129207851573347)) (leaf 46843117578)) (.fork (.fork (leaf 54139323) (leaf 1049828770395719859609753681960)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4473223) (leaf 139104127590573)) (leaf 461630923525)) (.fork (leaf 56892171) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(endC h 38 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 109411541508227)) (leaf 58039191)) (.fork (.fork (leaf 4506059) (leaf 638797008801739530532833755139)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4424105) (leaf 133606032564323)) (leaf 435857973953)) (.fork (.fork (leaf 55237185) (leaf 1153833264669805403740172337234)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 125906229502117)) (leaf 43756789853)) (.fork (.fork (leaf 53746059) (leaf 1010214688548219814063071363096)) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4456873) (leaf 138004616012003)) (leaf 457335431929)) (.fork (leaf 56515293) (leaf 97318524477487))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 121506572230797)) (leaf 38521659407)) (.fork (.fork (leaf 4972718) (leaf 841863304062557166928214392852)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4440493) (leaf 136905372803301)) (leaf 451026428647)) (.fork (.fork (leaf 55958169) (leaf 1242968575382764907675556429942)) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 131403384938543)) (leaf 50467438656)) (.fork (.fork (leaf 54516201) (leaf 1084509830362490931464203714614)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4473315) (leaf 139105067180253)) (leaf 467402990357)) (.fork (leaf 57252663) (leaf 102814740275227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 106113677861009)) (leaf 57613155)) (.fork (.fork (leaf 4489645) (leaf 140204444672183)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4407755) (leaf 132505178595473)) (leaf 51944013910)) (.fork (.fork (leaf 54843921) (leaf 1129066605497276867736515969096)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 124801751244899)) (leaf 41877512257)) (.fork (.fork (leaf 52822711) (leaf 955748349207967563039883952259)) (leaf 43433863667727))) (.fork (.fork (.fork (leaf 4440547) (leaf 138001260044443)) (leaf 453979579121)) (.fork (.fork (leaf 56154801) (leaf 2163392811492445440261135065858036871672676356)) (leaf 91819355463811))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,(monoC true 27 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 118207768879239)) (leaf 58384671)) (.fork (.fork (leaf 4522489) (leaf 747768376060085868192602570766)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4424149) (leaf 134705812644067)) (leaf 440556167885)) (.fork (.fork (leaf 55450203) (leaf 1178595087991454503742496931932)) (leaf 85214231748627)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 128108474425541)) (leaf 46173003905)) (.fork (.fork (leaf 53975463) (leaf 1020129090227928585098253926428)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4465183) (leaf 138005287166179)) (leaf 460288582399)) (.fork (leaf 56859399) (leaf 99516339658901))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(endC h 14 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 107212249784323)) (leaf 58006419)) (.fork (.fork (leaf 4506025) (leaf 734096635537178628)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4424081) (leaf 133605897822307)) (leaf 54628696190)) (.fork (.fork (leaf 55204413) (leaf 1143928535577249675704961974350)) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 124808194449539)) (leaf 43354087511)) (.fork (.fork (leaf 53582199) (leaf 990414902064898750246649167888)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4456857) (leaf 138004481400955)) (leaf 457066963705)) (.fork (leaf 56482521) (leaf 96218744414255))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 120407060602907)) (leaf 9328181252)) (.fork (.fork (leaf 4555257) (leaf 827006209981051255601953816590)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4440461) (leaf 136905372803241)) (leaf 445254361817)) (.fork (.fork (leaf 55827081) (leaf 1238016210762704572061983604852)) (leaf 86322065858587)))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 130307766132963)) (leaf 49796268086)) (.fork (.fork (leaf 54483429) (leaf 1084492905179650891422031331382)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4473289) (leaf 139105067032699)) (leaf 464718308107)) (.fork (leaf 57105189) (leaf 101716973658265))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 106115557138605)) (leaf 57809787)) (.fork (.fork (leaf 4489713) (leaf 140204578791547)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4407779) (leaf 132506789388489)) (leaf 53689057392)) (.fork (.fork (leaf 55024167) (leaf 1134023806189555049689116655690)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 124806046703747)) (leaf 42817151055)) (.fork (.fork (leaf 53205321) (leaf 990405230067978467210733617168)) (leaf 53331750412305))) (.fork (.fork (.fork (leaf 4456839) (leaf 138003407790235)) (leaf 455456154355)) (.fork (leaf 56318661) (leaf 95118293082253))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 119311307448473)) (leaf 58384727)) (.fork (.fork (leaf 4538769) (leaf 822053844696854088489839919116)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4424185) (leaf 136903761928345)) (leaf 443643552467)) (.fork (.fork (leaf 55761537) (leaf 1228113899115946189564484649072)) (leaf 85221748859011)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 130303738617901)) (leaf 47380054034)) (.fork (.fork (leaf 54303183) (leaf 1049843277800734667185996464168)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4473257) (leaf 139104664461493)) (leaf 463107498759)) (.fork (leaf 56924943) (leaf 100615582834823))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 113811198713999)) (leaf 58203051)) (.fork (.fork (leaf 4522393) (leaf 673482905652448238364382052364)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4424117) (leaf 134702322065461)) (leaf 437334549187)) (.fork (.fork (leaf 55384659) (leaf 1158785629363639204299945443412)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 125909316427875)) (leaf 44562194537)) (.fork (.fork (leaf 53778831) (leaf 1010224360840220446634527490072)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4456911) (leaf 138005018271867)) (leaf 458677773053)) (.fork (leaf 56548065) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 121510599237829)) (leaf 39058595863)) (.fork (.fork (leaf 5014111) (leaf 846815668756404478836625522710)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4440517) (leaf 136905641205941)) (leaf 452368769771)) (.fork (.fork (leaf 55990941) (leaf 1247920940039705221736103870584)) (leaf 88521223397517)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 131404458745903)) (leaf 51004375112)) (.fork (.fork (leaf 54663675) (leaf 1109271653573455062324326301760)) (leaf 70926084087873))) (.fork (.fork (.fork (leaf 4473337) (leaf 140200551833775)) (leaf 467671458581)) (.fork (leaf 57285435) (leaf 103915459813421))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 103915996946589)) (leaf 57432909)) (.fork (.fork (leaf 4489613) (leaf 140200686117039)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407707) (leaf 132503030833297)) (leaf 51272843340)) (.fork (.fork (leaf 54680061) (leaf 1119161876109595754168954421316)) (leaf 70926084087889)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 124801482776611)) (leaf 40266702889)) (.fork (.fork (leaf 5021748) (leaf 871577491081897872010833952800)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4440523) (leaf 136905775325399)) (leaf 452503003883)) (.fork (.fork (leaf 56007327) (leaf 1247920940039705221737177612408)) (leaf 89619258433539))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 113812943986823)) (leaf 58219437)) (.fork (.fork (leaf 4522395) (leaf 688339999733990169691568619526)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4424129) (leaf 134702322327605)) (leaf 437468783299)) (.fork (.fork (leaf 55401045) (leaf 1158785629363652716749034520660)) (leaf 80823433846787)))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 125909316690019)) (leaf 45099130993)) (.fork (.fork (leaf 53926305) (leaf 1010224360840251973481186525208)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4456927) (leaf 138005018534011)) (leaf 458812007165)) (.fork (leaf 56695539) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 106115691372719)) (leaf 57826173)) (.fork (.fork (leaf 4489725) (leaf 140204578857083)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4407799) (leaf 132507057823917)) (leaf 53823291506)) (.fork (.fork (leaf 55040553) (leaf 1143923699357457876775989264462)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 124806583574659)) (leaf 42951385169)) (.fork (.fork (leaf 53385567) (leaf 990414902064831194602836918288)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4456847) (leaf 138003407855771)) (leaf 455590388467)) (.fork (leaf 56335047) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 119311441272983)) (leaf 58384737)) (.fork (.fork (leaf 4538777) (leaf 822053845287149898848545570828)) (leaf 25840603766799))) (.fork (.fork (.fork (leaf 4424189) (leaf 136903762026649)) (leaf 443777786579)) (.fork (.fork (leaf 55777923) (leaf 1228113899115955196763739390064)) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 130303738880045)) (leaf 48051224604)) (.fork (.fork (leaf 54319569) (leaf 1059748007188411278803332268172)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4473267) (leaf 139104933028021)) (leaf 464315605771)) (.fork (leaf 57056031) (leaf 100617059360903))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 106113677893785)) (leaf 57629541)) (.fork (.fork (leaf 4489665) (leaf 140204577906811)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4407759) (leaf 132505178595529)) (leaf 52212482138)) (.fork (.fork (leaf 54860307) (leaf 1129071441200555326253214793800)) (leaf 70926889525345)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 124802288115811)) (leaf 42414448713)) (.fork (.fork (leaf 53002939) (leaf 965653078595662189055595044870)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4440549) (leaf 138001260109979)) (leaf 454113813233)) (.fork (.fork (leaf 56171187) (leaf 2832537685053138941085243776625896084418019386)) (leaf 94018647187587))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 118209782161559)) (leaf 58384717)) (.fork (.fork (leaf 4522493) (leaf 767577834835439091427274178582)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4424157) (leaf 134706081079523)) (leaf 440690401997)) (.fork (.fork (leaf 55597677) (leaf 1183547452611514839356069363806)) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 129207851311203)) (leaf 46574649350)) (.fork (.fork (leaf 54122937) (leaf 1030033819615609698666218127392)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4473219) (leaf 139100905971885)) (leaf 461496689413)) (.fork (leaf 56875785) (leaf 99516876496949)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 107213323526147)) (leaf 58022805)) (.fork (.fork (leaf 4506029) (leaf 7194383321030331514884)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4424089) (leaf 133605898084451)) (leaf 434381398715)) (.fork (.fork (leaf 55220799) (leaf 1143928535577249675705230868558)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 124808731320451)) (leaf 43488321625)) (.fork (.fork (leaf 53598585) (leaf 1005271996146404660473263865878)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4456865) (leaf 138004481663099)) (leaf 457201197817)) (.fork (leaf 56498907) (leaf 97318390046765))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 120409073868827)) (leaf 38118957065)) (.fork (.fork (leaf 4563499) (leaf 836910939368709852820780105746)) (leaf 35737953542185))) (.fork (.fork (.fork (leaf 4440477) (leaf 136905372803273)) (leaf 450892194535)) (.fork (.fork (leaf 55941783) (leaf 1242968575345848894931856703606)) (leaf 86322065875085)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 131403384741935)) (leaf 50064736314)) (.fork (.fork (leaf 54499815) (leaf 1084509830141125496230477217846)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4473305) (leaf 139105067163771)) (leaf 464852542219)) (.fork (leaf 57236277) (leaf 102814740209691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 105015105904687)) (leaf 57465681)) (.fork (.fork (leaf 4489627) (leaf 140203907735727)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407735) (leaf 132505178546321)) (leaf 51809779796)) (.fork (.fork (leaf 54712833) (leaf 1119166712108040132263515553860)) (leaf 70926621089889)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 124801482793059)) (leaf 41206341687)) (.fork (.fork (leaf 5218508) (leaf 935920755438411884356153589818)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4440541) (leaf 137997233135739)) (leaf 452771472107)) (.fork (.fork (leaf 56138415) (leaf 1257824460501553204927940493436)) (leaf 89620063739907))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 117110136316053)) (leaf 58384657)) (.fork (.fork (leaf 4522461) (leaf 747749031476021552104815771662)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4424137) (leaf 134705544192197)) (leaf 440421933773)) (.fork (.fork (leaf 55433817) (leaf 1178586625400023222798062420060)) (leaf 85214231748619)))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 128108474212521)) (leaf 45636067449)) (.fork (.fork (leaf 53959077) (leaf 1015176725534081272640691126410)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4456953) (leaf 138005152948451)) (leaf 460154348287)) (.fork (leaf 56728311) (leaf 99513654517813)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 107211712913411)) (leaf 57990033)) (.fork (.fork (leaf 4506001) (leaf 140204713140347)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4424077) (leaf 132507191877839)) (leaf 54494462076)) (.fork (.fork (leaf 55073325) (leaf 1143928535577245169356555534414)) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 124807926014083)) (leaf 43219853397)) (.fork (.fork (leaf 53565813) (leaf 990414902064898750246649135120)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4456855) (leaf 138003676356763)) (leaf 455858856691)) (.fork (leaf 56367819) (leaf 96218610196615))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 120406926319643)) (leaf 58399683)) (.fork (.fork (leaf 4555249) (leaf 822053845287203943693542785036)) (leaf 34638307647519))) (.fork (.fork (.fork (leaf 4440451) (leaf 136904835899593)) (leaf 445120127705)) (.fork (.fork (leaf 55810695) (leaf 1228113899115955198964373258352)) (leaf 86322065793051)))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 130307497681093)) (leaf 48856629288)) (.fork (.fork (leaf 54352341) (leaf 1079557465668652625655670014100)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4473285) (leaf 139105066770555)) (leaf 464584073995)) (.fork (leaf 57088803) (leaf 101716972740661))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 106115288703129)) (leaf 57662313)) (.fork (.fork (leaf 4489695) (leaf 140204578660475)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4407775) (leaf 132506789388457)) (leaf 53286355050)) (.fork (.fork (leaf 54893079) (leaf 1129071441495734758279360872520)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124805778268291)) (leaf 42686259806)) (.fork (.fork (leaf 53188935) (leaf 985462537371051437238592258062)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4440573) (leaf 138001528610971)) (leaf 455321920243)) (.fork (leaf 56302275) (leaf 95117218521101))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 119311039013063)) (leaf 58384725)) (.fork (.fork (leaf 4538755) (leaf 817101480593356630685620125706)) (leaf 14844279480323))) (.fork (.fork (.fork (leaf 4424177) (leaf 136901614280857)) (leaf 443509318355)) (.fork (.fork (leaf 55630449) (leaf 1198399711211152762293703704676)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 129207986053219)) (leaf 47245819920)) (.fork (.fork (leaf 54155709) (leaf 1049843277800734667185862017064)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4473241) (leaf 139104396091565)) (leaf 462973264647)) (.fork (leaf 56908557) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 113811198697607)) (leaf 58186665)) (.fork (.fork (leaf 4506097) (leaf 653673446877058986333161201670)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4424109) (leaf 133606435217507)) (leaf 435992208065)) (.fork (.fork (leaf 55253571) (leaf 1158785629216065251710269030484)) (leaf 80814775779332)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 125908377215173)) (leaf 44025258081)) (.fork (.fork (leaf 53762445) (leaf 1010224359954776731096469012504)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4456897) (leaf 138004750229731)) (leaf 458543538941)) (.fork (leaf 56531679) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 121506840682651)) (leaf 38655893521)) (.fork (.fork (leaf 5014110) (leaf 846815668756404478836625424406)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4440501) (leaf 136905641074869)) (leaf 451160662759)) (.fork (.fork (leaf 55974555) (leaf 1247920940039696207939779362936)) (leaf 88521223381137)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 131403384971311)) (leaf 50601672770)) (.fork (.fork (leaf 54532587) (leaf 1109271653573446052925511303232)) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 4473317) (leaf 139105067229307)) (leaf 467537224469)) (.fork (leaf 57269049) (leaf 102814874558491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 105015105871919)) (leaf 57449295)) (.fork (.fork (leaf 4489617) (leaf 140203773255855)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4407731) (leaf 132503030849709)) (leaf 51407077454)) (.fork (.fork (leaf 54696447) (leaf 1119166711812874212685653246020)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 124801482776643)) (leaf 40669405231)) (.fork (.fork (leaf 5021876) (leaf 911196408632676376074215096368)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4440533) (leaf 136905775554777)) (leaf 452637237995)) (.fork (.fork (leaf 56122029) (leaf 1252872095844639916863203786938)) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 114909770817677)) (leaf 58383297)) (.fork (.fork (leaf 4522433) (leaf 708149458509379421723259224078)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4424133) (leaf 134705544077493)) (leaf 437603017411)) (.fork (.fork (leaf 55417431) (leaf 1168690358751333830316596461656)) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 127008827564131)) (leaf 45501833335)) (.fork (.fork (leaf 53942691) (leaf 1010224360840251973481320742936)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4456945) (leaf 138005018599603)) (leaf 460020114175)) (.fork (leaf 56711925) (leaf 99509627953203)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 107211444477955)) (leaf 57842559)) (.fork (.fork (leaf 4497955) (leaf 140204578889919)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4407803) (leaf 132507191861423)) (leaf 54225993848)) (.fork (.fork (leaf 55056939) (leaf 1143928535060736335292688089166)) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 124807791796355)) (leaf 43085619283)) (.fork (.fork (leaf 53401953) (leaf 990414902064898750246514917392)) (leaf 53332287348809))) (.fork (.fork (.fork (leaf 4456849) (leaf 138003542139035)) (leaf 455724622579)) (.fork (leaf 56351433) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 120406926254107)) (leaf 58384753)) (.fork (.fork (leaf 4555235) (leaf 822053845287203942044074016780)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4432411) (leaf 136904835899561)) (leaf 444985893593)) (.fork (.fork (leaf 55794309) (leaf 1228113899115955198962762645616)) (leaf 85222285795459)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 130303739076653)) (leaf 48453926946)) (.fork (.fork (leaf 54335955) (leaf 1074605100974805312646807699506)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4473269) (leaf 139105066262651)) (leaf 464449839883)) (.fork (leaf 57072417) (leaf 100617059377319))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 106114751783085)) (leaf 57645927)) (.fork (.fork (leaf 4489675) (leaf 140204578398331)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4407763) (leaf 132506789224649)) (leaf 52883652708)) (.fork (.fork (leaf 54876693) (leaf 1129071441495734758279226654792)) (leaf 70926889590881)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 124805644050563)) (leaf 42548682827)) (.fork (.fork (leaf 53008689) (leaf 980510172086854270676569718796)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4440565) (leaf 138001394393243)) (leaf 454248047345)) (.fork (leaf 56187573) (leaf 95111849812011))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 119311039013061)) (leaf 58384719)) (.fork (.fork (leaf 4530727) (leaf 792339655980340863884071403552)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4424165) (leaf 135804116164759)) (leaf 443375084243)) (.fork (.fork (leaf 55614063) (leaf 1193447346517305449837751713954)) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 129207851573347)) (leaf 46843117578)) (.fork (.fork (leaf 54139323) (leaf 1049828770395719859609753681960)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4473223) (leaf 139104127590573)) (leaf 461630923525)) (.fork (leaf 56892171) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 109411541508227)) (leaf 58039191)) (.fork (.fork (leaf 4506059) (leaf 638797008801739530532833755139)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4424105) (leaf 133606032564323)) (leaf 435857973953)) (.fork (.fork (leaf 55237185) (leaf 1153833264669805403740172337234)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 125906229502117)) (leaf 43756789853)) (.fork (.fork (leaf 53746059) (leaf 1010214688548219814063071363096)) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4456873) (leaf 138004616012003)) (leaf 457335431929)) (.fork (leaf 56515293) (leaf 97318524477487))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 121506572230797)) (leaf 38521659407)) (.fork (.fork (leaf 4972718) (leaf 841863304062557166928214392852)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4440493) (leaf 136905372803301)) (leaf 451026428647)) (.fork (.fork (leaf 55958169) (leaf 1242968575382764907675556429942)) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 131403384938543)) (leaf 50467438656)) (.fork (.fork (leaf 54516201) (leaf 1084509830362490931464203714614)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4473315) (leaf 139105067180253)) (leaf 467402990357)) (.fork (leaf 57252663) (leaf 102814740275227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 106113677861009)) (leaf 57613155)) (.fork (.fork (leaf 4489645) (leaf 140204444672183)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4407755) (leaf 132505178595473)) (leaf 51944013910)) (.fork (.fork (leaf 54843921) (leaf 1129066605497276867736515969096)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 124801751244899)) (leaf 41877512257)) (.fork (.fork (leaf 52822711) (leaf 955748349207967563039883952259)) (leaf 43433863667727))) (.fork (.fork (.fork (leaf 4440547) (leaf 138001260044443)) (leaf 453979579121)) (.fork (.fork (leaf 56154801) (leaf 2163392811492445440261135065858036871672676356)) (leaf 91819355463811))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 118207768879239)) (leaf 58384671)) (.fork (.fork (leaf 4522489) (leaf 747768376060085868192602570766)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4424149) (leaf 134705812644067)) (leaf 440556167885)) (.fork (.fork (leaf 55450203) (leaf 1178595087991454503742496931932)) (leaf 85214231748627)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 128108474425541)) (leaf 46173003905)) (.fork (.fork (leaf 53975463) (leaf 1020129090227928585098253926428)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4465183) (leaf 138005287166179)) (leaf 460288582399)) (.fork (leaf 56859399) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 107212249784323)) (leaf 58006419)) (.fork (.fork (leaf 4506025) (leaf 734096635537178628)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4424081) (leaf 133605897822307)) (leaf 54628696190)) (.fork (.fork (leaf 55204413) (leaf 1143928535577249675704961974350)) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 124808194449539)) (leaf 43354087511)) (.fork (.fork (leaf 53582199) (leaf 990414902064898750246649167888)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4456857) (leaf 138004481400955)) (leaf 457066963705)) (.fork (leaf 56482521) (leaf 96218744414255))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 120407060602907)) (leaf 9328181252)) (.fork (.fork (leaf 4555257) (leaf 827006209981051255601953816590)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4440461) (leaf 136905372803241)) (leaf 445254361817)) (.fork (.fork (leaf 55827081) (leaf 1238016210762704572061983604852)) (leaf 86322065858587)))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 130307766132963)) (leaf 49796268086)) (.fork (.fork (leaf 54483429) (leaf 1084492905179650891422031331382)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4473289) (leaf 139105067032699)) (leaf 464718308107)) (.fork (leaf 57105189) (leaf 101716973658265))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 106115557138605)) (leaf 57809787)) (.fork (.fork (leaf 4489713) (leaf 140204578791547)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4407779) (leaf 132506789388489)) (leaf 53689057392)) (.fork (.fork (leaf 55024167) (leaf 1134023806189555049689116655690)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 124806046703747)) (leaf 42817151055)) (.fork (.fork (leaf 53205321) (leaf 990405230067978467210733617168)) (leaf 53331750412305))) (.fork (.fork (.fork (leaf 4456839) (leaf 138003407790235)) (leaf 455456154355)) (.fork (leaf 56318661) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 119311307448473)) (leaf 58384727)) (.fork (.fork (leaf 4538769) (leaf 822053844696854088489839919116)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4424185) (leaf 136903761928345)) (leaf 443643552467)) (.fork (.fork (leaf 55761537) (leaf 1228113899115946189564484649072)) (leaf 85221748859011)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 130303738617901)) (leaf 47380054034)) (.fork (.fork (leaf 54303183) (leaf 1049843277800734667185996464168)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4473257) (leaf 139104664461493)) (leaf 463107498759)) (.fork (leaf 56924943) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 113811198713999)) (leaf 58203051)) (.fork (.fork (leaf 4522393) (leaf 673482905652448238364382052364)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4424117) (leaf 134702322065461)) (leaf 437334549187)) (.fork (.fork (leaf 55384659) (leaf 1158785629363639204299945443412)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 125909316427875)) (leaf 44562194537)) (.fork (.fork (leaf 53778831) (leaf 1010224360840220446634527490072)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4456911) (leaf 138005018271867)) (leaf 458677773053)) (.fork (leaf 56548065) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 121510599237829)) (leaf 39058595863)) (.fork (.fork (leaf 5014111) (leaf 846815668756404478836625522710)) (leaf 35738356146207))) (.fork (.fork (.fork (leaf 4440517) (leaf 136905641205941)) (leaf 452368769771)) (.fork (.fork (leaf 55990941) (leaf 1247920940039705221736103870584)) (leaf 88521223397517)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 131404458745903)) (leaf 51004375112)) (.fork (.fork (leaf 54663675) (leaf 1109271653573455062324326301760)) (leaf 70926084087873))) (.fork (.fork (.fork (leaf 4473337) (leaf 140200551833775)) (leaf 467671458581)) (.fork (leaf 57285435) (leaf 103915459813421))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xbfc112828b0bce11b424d826d0b860f4c1e783bd0126153c05980968bd7001c00984410ba205540ad816102d20aac0b1827302ba055c2f545e1800e004c221844104f6175413c85dd04fa078c0ee81d3039206fc0da82d305920b040c88189030205e40b885e104e617ac0ab815d02c605a42ec816f031e05dc0c3817e8bbb00040058007002611042e8815502b6058420c85dd0bda09cc0f58157055605740b7816302ee17640bf818f030d175600480150006003c003801307520e9c1d283ab088e11242218295008608d419182190ba2055426584df09ae0fec1fc843907fa1324148828d04de09ac1448271062a177c0a482a5041607b40b1830705ee05a40fe81dd02de074c0bb81c902fe06fc0c381b5031e175413e85dd0bda07ac2ec81568bab00040038013002211142208145001a09ec14a8043046a0c8c2e583410b9a050c126813b0bc60e5c1ca82d30592066c0c9818b030605ec0b985d503d607cc2ee82ff03f60a2c182845f08b60824186827306260a3c15682af042e0c6c241849102e20ad40b28321052605e41538223095a12fc25d818102ae08940c482a10322053c14d819905320b1c0a382d104d206cc16c82df0502179c13685d304fe0d142f480db01ce02f405f80c90aea16b421285808ba7010413385e3072e0e5425784850b7a16bc07f8113021d17560038013088217642ea8157032217ac0c4827303020ab40bc81708bc7002400a8003001e001c00983a90756111c2248443088209ec2e8815502b605842a2804d00b201442f181570bd609cc155816f02ee05fc0c3818f0bda09f42e985e5051a09e42ef84df07fa176c0f6829104e207ec2eb82a503e607740b181eb03a60ab40e48171037e05e40da818105a6062416485d5032117b6000800b0006003c1d383a50826105420b826904d609bc0a382a1029e0a622f2c0070026111c13d85d3051a177c0f685e503d6078c2f081dd02e2074c0bc81c9030206fc0c481b503220b4c16482c08bd700040058003001e0e9c1d283c107860f14134826b04de051c150814f05311786001800f07520eac13d85d102aa056c0b082ab055a05bc0b18177054a05fc1388187086e063c14482bf05ea0b1c0ed82d103a206cc0e381bc8bcb000c0078007002600441d483a7074a11142248441002e0514016802f006a00dc13d8295008608e412e8235064608642e585cd0286093409d85d102aa056c0b085dd0bca0a4418a85d70bc2082c0ee8163060e074c15281fd039209c417f81bf08020f9c1db83b5086e0a2c0da826f04d6117c22d82d30542052413982c9029e0a6c15582c1053205bc0c8814702ee0624134817f0302061c0bc818f05660afc16382d103660b6416f82810bce09b41e783bd07ba0f4c2a7809701a6040c05980e70226022c05c80c3018a03b4077856704b6169c25182550bd20d1413f845d085e16742ae8253084e166a2f4c017028a08e42e68143049a04ec13a83f707aa15aa2f3c001000a006c2e5832906620ccc1a5823d0a3d17960048015000e004c22282950086144424d829705160c9c17f832103fa085c18382110415178e0048015000e004c22284470892110c14a804302ba058c0b4816f02ee05fc0c3818f0bb207ac0f981fb0bb609e42ee827d0ba60a342ef81ed0bc20a44288849b052e0a2c19382ff064207f410b83070422082a2f0c00700261114220827b052a010c11a832304320c542eb820b03ba0c1c0e981fd03920bfc0df828b036a117c169827305920ab41608171032205e40c481808bbf001c009844508920a540218235064608642e781ff03ea0c040fe828b060e126c1058315052117760038013088a111c2248295008608d4191821908c211ac24c828b051a0a4417f831503fa082c18345db801200540038013088e112414a80430a16137c26b829705220a3419383050642082410b83128bb300040058003001e001c00983a90756110c220827b03c607740e981c9037e06d40d682cb0bb209e421c83fd051209c417a82a703b605940e8816b038e05c40de8179036606040d58189059206440cd85d5032609f40c58419030609cc0bd8173055d1766000800b0006003c003801307520eac221844104f60afc16182c70326062c0c1817b02e6176413e841904e60ab4157817102ca05e4153818104e2062421b819105120b0417a82c903b606ac0e881b3038e06f22ecc003001e0ea41d5827b05a60b4416481b3058206f40c881c7031207440c081db02f20bd40b8828902d610dc0b282a704e1175e00480150006003c1d582950086078c17b81eb051207cc28681fb052e0c1419382090642085c18945d58006003c1d5827b03320b04163827905a210e40d98289037a0bd40e381db03a1174e00480150006003c003801307561114224827b052a010c28784d909ae12742368297051209e4148828b064e0afc19082c7042e0b4418981b3041206f410181c703fa074417f81db03d60bd22e8c0010016000c00783a7074a05440a785d1028e09a41cd839f04d609bc0a4829f02991746000800b0006003c1d383a502960a640a6826b053e0e8413745cf800e004c2238449052a010c11a83230432084c10682050612082c1468315093a0a422e6c13f0279172e001800f000e004c1d383a5088611040068045046e0e7428b85190b8d) (ReplayFast.packedGroup 4 0x72416081bf059206d416945d18006003c003801300220ea41d383a50756111422384490886005c0a28035006e09ec14a80430472097411a8323043217340a1824d0276173c0ff85d102aa178c1cb83950baa09e42ee827d0bc207ac2f5816f02ee05fc0c3818f057e0b1c16881b302ba0a940ab827108020f9c1db83b5086e09bc1358289054205240a7829b0532051c13485d9051a1274236829105160c5418082ff03da07f417b820303ba082418681d306260a3c0e482170636120c16f832105260a0411184ad044a179c13683d3079e0ef42a780d30206039c08980b9018a03b42b3856104b612c42d345d98006003c003801300220ea422284490886005c0a28035006e09ec14a80430472097411a83230432084c2e68143049a04ec2f18397072a175413c85dd04fa17840f581f303f617ac0b7817702fe061c0c782bf058e0b440d985df060a07b410482f703ba074c0e482df05021764148849b05160bfc0fe830704160c3c108828f042e0c6c24183210526088c25682250bce09b41e983cf077a153c069810301ce044c05c80c501da159c2b0825b0962169a2ecc009002a001c0098011088a005c0a28295008608e411a832304321734126813b0bc614241ca85d50bc207ac18a831304160c3410b8307051e0c840fe84830446)) (q (ReplayFast.packedGroup 3 0x7940ef81d5039607040db82d505960b0c0c9818b030605ec0b982ad055e05c415a816502f206040c4819105820b2416981b505b606fc17081c90502074c0ee82f70512138421a8433086e0a44137826b04e20c541898149054e082c18682170636055c183828f06420a4c15081fd0906088c256814f05360bfc11282990516179c0a3845b092212fc25d826d04d2174c13f83450bd2036c08b80e7025602fc06481270b5a16f425885808b9f002400a8003001e001c00983ab088a110c220827b0b9e07fc2ea82790bba09f42e8816309b211a4236828904e60a2c156830102e207b40bc82f7030207740c481d30322) (q (ReplayFast.packedGroup 2 0xa342e5827308be125c145829105fe0c540fe820b060d172e0008009002a000c0078007002600441d483a7074a0eac22284470892110c0a28041001a09ec14a804304ce08d419182190b960d042e68143049a04ec2f18397072a175413c85dd04fa17840f581f303f617440b185cf051a177c18281ed0412) (ReplayFast.packedGroup 0 0x700261114223844908820a540218235064608642f081eb0b9e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1000000000001001000000000200000210000082000000010400800181000240 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001001000000000200000210000082000000010400800181000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xd042e68143049a04ec2ee839b073e0f04209826b04de09cc13e8149029a0a7c0aa815b02c20aac0b7817702fe061c0c78219063a087c1498223064e12b411482970a22143c286850b05220a2413c8317057e083416385cf05a207fc0d981bd0bb607b417b81dd03a6072417281bf05be0b6414085350a6609441a68351049609fc14184af0842107428185930112037c05980e7014a031c2c6858708ce16aa2edc0010016001c0098011088a0e2c1c481450082003413385cb068217340a1824d0276177420981f5060207f4145830708b612fc187828f0906124425d85050b6a038c08780e7022602fc06480ff0b5a16f425784b10b011776000800b00120054001800f000e004c00883a9074e0eac22284470892110c22084c5071e0e341c58389028a010413d804304ce08d4110821b0b960ca41a085cd0286093409d8269028e052c0a685dd076a0fe421983a1078610541388279051209bc139827d053e05540ad82a502c2058c15582ad02de05c40bb817902fe06040c38189031e064415f82c10bb20b1c164829105a20b4c18b81b3036a08340de81bf0b9e071c0e481ff03a2074c0fb81db03ba07bc17a82f70ba20be40f581ed051a077c0f981f50602174c0ea81fb03fa0a2c10c831d03961754183821f052607041708229061e0c9c25684bf05b60a0414782970a6a120c24884bb0a0a0d342da827f021e12bc08980ff0b791776000800b00120054001800f000e004c00883a9074a0eac22284470892110c22084c5071e0e341c58389002e0514020827b008608e413382350442086c2e58329068217340a1824d027609ac14c814f02a205540ad81610bba0ec41d983b707f610d41e2841704e209e4144827304fa0a94155816302de0ab40bb817102fe05e40c38181031e062415f8191058e0b042ec82d105920a440d982d3062e06f40da820d038e06fc0e881c903b6074c17a81dd03d60bdc0f981ed03f607d42ea81fd0452173c0ff81f7060217440f7828b051a0be418385d303be0c3c10c831d03aa0a3c10f82930396120c2488327095a12ec0e082e1052e0b6c14085050a6a16d41a6810f04fe044c25780ed0abd173e0048015000e004c22384c500860c242e7828d0432143c10f8327052d1776000800b00120054001800f000e004c00883a7075611142238449088613141c7838d07160e2400b814500560104006827b008608e413382350442086c2e58329068217340a1824d027609bc150815702ba058c0b4816f02ee05fc0c3818f0bba117c234849708320a2c146829104fa0c5c106830903fe0c040f685db058e0b440d981bd038e07440ed85e103d60bfc0fe85d7060e0a24105830f05ee0c5414781dd04320c7424181d3043e0a4c0e48223064e12b40df82df04520a5c16c82810a0a14d4128834d04fe12bc25c85b101c6043c0738113017e03dc07f858b0b7a12f42c245e18006003c1d483ab04f6078c17a81dd0512074c21b8439039209c413c81bf054e06d40b282d302d60b240b882c102f206440c481808bb7000c00783a903320afc0c8827903120ff40c0827102f20a9c0b8816b02c9177600380130892110c220827b04e60ab40b88179030206240c885dd059206ac0d981bd038e07440ed85db052212642ec827c8bb7002400a80070026111c22184c5008608d4110821b062e08342ed828d0a1e11ac14b827d064e0b4c10f81b5043206fc2e781c903fe074c2e881dc8bb700040058009002a000c0078007002600441d58443098a0e3c1c6838b0712005c0a2802b0082010c11c8267046a08842e5832906821734126813b061207fc2ed8219063a087c1498223064e08a414b850d051217840f682f703ba074c0e482e5037e0b7c0da82d905020b4c2ef853504fa07f4128834d06a2114c22a830704fe0a0c18784af0a060a3c2c38483097203dc2d88113021d17860058007002600442228389028a010400682670b9a093409d81f5060207f4145830708c20c3c2a3828f00f6120c2488505097602cc05685b48bb7000c007800700260eac222844304f60c542e9820b03da0c1c0f281fd03be07540e581c1036e177c0da81bf0392074c0ee81e305ee07ac14482ff0bb60a2c165846105aa09f22efc003001e001c00983ab088a110c13d81ad05a60b2c13e85db08c20a2414582f505fe07aa2eec003001e0ea40cd82c1032609e40c583fd030609c40bd82a702e60abc0b245db8006003c1d48437087209c413c82a7058605940c982af031605cc0c1817a8bb3002400a8003001e001c00983ab088a111c262827b0086144427084df0936127414b828904f20a2c14683270582087c164821905a6084c0da820d037e0c240e481ff03a60c040ee81ed05ed175e0048015000e004c2238449098a010c28684e109b20a5c148828d064e0c1c10f820b04320c522eac009002a000c007800700260eac2238449098a088c10f8219042608342e781ff0ba20a3418282090ba607b417b82890a1a138414b8291064a0c4c10e82168ba7001c0098445089207d418081fd05160c1c24d820b062a0a422e8c009002a000c007800700260eac22284d908da0a2414582f7060207b22e7c0070026111c22482050612082c1468315093a0a422e6c13f0279172e001800f000e004c1d383a5088611040068045046e0e7428b85190b8d) (q (ReplayFast.packedGroup 5 0x53414f81550bce0b1c16881b3037a071c0e881db05120bdc17a81dd03d6074c0f981c905ca07ec0df82df060a0b6414082090bc60a44272849b09c61764145819105fe06240fe8181060e05e4105830f02e2084414782ad042e0c6c2418163043a0a4c1528325095a09c4114840107ce179429a8533049e10742498251069a092c2f0827f08e610842ba8593013e02cc04445e38002002c0038013088a110c1c4814504f61734126813b0bba104c13e85e7058e0b440d983150626082c1868217060e0a3c10e81fd064a0bfc114828b0bca11b424d84930bc5179e000800b0006003c003801307520e9c1d284410bba0e6c1cf83c104d609bc1398149029a0a7c0aa815b02c20aac0b7817702fe061c0c78199057e064413c818907fa06041388179054a05c415681628bcb0004004838f071a172c1948341037a0b7c172828105060d4429a45e38002002c001800f000e004c00883a9074e0e9422184410712051413d85cd049a04ec2ee839b073e0f04209826b04de09cc13e8149029a0a7c0aa85e307fa09c41528163055a05c40bc8181031206440cc82c705a206cc16c81bd05be071c172828103a2076c17a81eb03e607ec1828209061a0c4c1478217090612442f0821d04520c922f1c00100160054001800f000e004c00883a7074a110c220838b07120514020827b04ce1734126813b0bba0e6c1cf83c1082609ac137827304fa05240a6829f02aa056c0b082ab02de05dc0bf8187031e09e42e182bf01260b1c05982d1015a06cc0de81c703a2076c17a81eb03e607ec1828209061a0c4c147831b090612442da84bb0525177e000800b00120054001800f000e004c00883a9074e0e941d584450892110c220838b07120514020827b04ce17340a08143049a04ec2ee839b073e0f04209826b04de09cc13e8149029a0a7c0aa815b02c20aac0b7817702fe061c0c785110a1a142c148828904f20c5417b82bf04160774163830703a60b440fe81c9036606fc16f81bd036a0b6414081c705ca0b4c0e882c903b60b0417a819103d606240f982ff030207ec1458179060a116c0b88209061a0ab4189828f02c6120c2488505054a09c420083e70bc208a4111821f06360a4c25684bf097616d405680e3021e02cc0738113010602f407f85750b820fb428385728bc30004004838f071a0e2401381450056010413385cb06520d042e6824d0276177429a853304a20d341a8824b0b6609fc14180ad0842107405980890b25176e000800b00120054001800f000e004c1d383a507561124221844108c613141c7838d0716005c0138145005609ec0218239046a088410d85cb0652) (ReplayFast.packedGroup 3 0x172c19483410b9a093409d85dd07360e7c1e0841304d609bc139827d0292053414f81550bb6084c10685cf03fe174c0f681e50bbe077c14b81d5064e072c10f81c10bc6138421b84390bae0a44138827903fa0c541528163055a05c40bc81810312064416082c905a606d416d81bf05c20724173828103a607740f181eb03e60bfc0fd828b060a17541868229051e14d4241849106a2178424982828bc700040058009002a000c00780070026001400883a9074e0e941d584450892110c220838f071a0e2c1c48027028a00a4015827b0b960ca41a085cd0286093409d85dd07360e7c1e0841304d609bc139827d0292))) (q (ReplayFast.packedGroup 2 0x143c26c849d08da0a5c144829105160c9c17a8317043e07ac106821905fe173c18a81fd03fe080c2e88209061a0774189828f03a6085c24181c905ca08740df82df064a0b6414082290bc1172e000800b00120054001800f000e004c00883a9074e0e94222844908861104262838f071a0e240a2827b0086) (q (ReplayFast.packedGroup 1 0x441d58445088e112422184c50712051413d8043046a088410d85cd049a04ec2ee841304fa179c16382d1036606f40e381d103b6172c14684db09ba) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x1000000000001001000000000200000220000082000000010400000081000240 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001001000000000200000220000082000000010400000081000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4fc0a184e90896113c228845f08320f14145827d04de0c0415081ed02ae0bdc0ae81dd02c6074c0b481c902de06fc0bb81b502fe0b4c0c382c9031e0b0415f8191058e06241688181036605e40de8171038e05ac0e8816503b60a9c17a827103d60f9c17f81fd060e082c187831504320c7410f8327052e0e5c1ca82930ba20a3c25684f1090615d40798113020e04442b8843b0b891766000800b00120054001800f000e004c1d383ab088a111c224844309fa13e427b84f504f209ec144828d0522010c11a822104360c5c106830903fe054c0ab815d02c6176422f8419078a0a2c13e826f06020a8c0f6815905ee057c0ee816503a605ac0e48171037e05e40da818105a6062416482c103211766000800b00120054001800f000e004c1d483ab088e1124221844109fa13e427b84f504f209ec144828d0522010c11a822104360c5c106830903fe07dc0f782f903be07540e581c1036e09cc156817102f206040c4819105820b242ec83b7082e09c413e82a705aa059416582af058605cc0c9817b0316060a2ecc009002a000c007800700260e9c1d58445088e112427e84f909ee13d413c827b05120a341488043046a088410d8317041a0c240ff826f0b9a0a8c23081590516057c180816503da0abc17b817303ba05ec0e981830392062c0df8193036a0b0c0d682ca8ba3002400a8007002600442228447089213f427c828d0522010c11a822104360c5c27684eb051e0a2c18782ff060e07f22e9c0010016002400a80070026110c22084f504f209ec0d582d1059209f41608419032209cc0c482ad030205e40b845d58002002c00480150006003c003801300220ea41d58445088e1124221844109fa13e427b84f504f209ec144828d0522010c11a822104360c5c106830903fe173c09d83dd0baa09c4152816302d205bc0bb817f030e063c15f82c70ba613b4275828f05160c3c180830703da07f417b82ff03ba07ac0e982f50392076c0df81d1036a071c0d681bd059606cc16182d1032609f40c58419030609cc0bd81730bad174e000800b00120054001800f000e004c0028011074e0eac22284470892110c27e84f909ee13d413c827b05120a341488043046a088410d8317041a0c240ff85d307a2174413782a102ae0a9c0b2816b02e205e40c0818903220b0416481ab036606f40e381d103b60bd40f585d908be1064145827d06020b4c0f681b505ee06fc0ee81d30391176600380130882176413945d18002002c00480150006003c003801300220eac22284470892110c220851509fa13e427b84f504f209ec144828d0522010c11a822104360c5c106830903fe07dc0f782f903be07542e7813f028613a41d883e1078a105c139827d055a05c40bc81810312064416082c905a606d40df81c905ce074c14181dd05ee07b40fa830103fa0a2c18384ef04160c3c18a828f04320c742e8821f01c60c9c0738297017a0e5c2ba84ad0525174e000800b00120054001800f000e004c1d584470892110c22084fd09f213dc27a801704f209ec144828d0522010c11c82350442086c18b820d061207fc0fb81ef05f2077c0ea85d304e60ab40b88179030206240c882c1059206ac0d981bd038e07440ed82f503d6176420b827d05a606d40df81c905ce074c14181dd05ee07b40fa81fd060e0c3c14785d1090e04d42a88139025d176600480150006003c0038013074e0eac1dd8445088e112427e84f909ee13d4144828d0522010c11a822104360c5c106830903fe09bc2b285cd01021184059828b015a0c0417f81ed03fa0bdc18381dd061e074c14782e50ba20a0a2e9c0010016002400a8003001e0eec27b84f5078a174c2b2809d016602022ebc0010016002400a8003001e001c00983a7088613d413c827b055a0abc0b8816502f20a9c0c0815703120a840c8826f0582105c16482d304f917560058009002a000c0078007002600441d483a7075611142238449088213f427c84f709ea005c006827904f60a241468291008608e411a822104360c5c106830903fe173c09f814309d20edc1f383cf077a09bc2a782a1012e034c09781570166039c09c815d00f602e405d813502c6159c27d85d304e6151c156846102e20a2c0bc8301030207b40c482f70322077416081d3059206ac0d981bd038e0b940e8828303b6174417a828f03d60c3c17f830703f9174e00580130022173c09f814309d2112c22785708ba3010413385cf0276121c24985b28b9f0514126813c8b9b002c00480150006003c003801300220eac1dd84470892110c231851509fa13e427b84f5002e003413c827b05120a341488043047208d4110821b062e083418481ff03ee07bc17c81df03aa072c0e081b704fa151c16982d500f602d4074812d036a0b2c05980e7022604e40df82e10586025c05680d1020a04cc0e482e70502064c2b285ab03a6062c27581dd03060bdc0bd81ed02e607d415781fd02ca0c1c0af820b061e056418a82a304320c7414e821f04460c9c1128297072e0e54149828f09761734198834704da0a0c1e783bd0902121c2a945cd8002001400d85cb06521734199834b047a147a2e6c003001e00441dd8017008208e4133826d079e0ef424085530a9e16d424a84790a99172e001800f000e004c1d383a5088611040068045046e0e7428b85190b8d) (ReplayFast.packedGroup 6 0xa6c2eb83dd07be09b419782748baf00040058009002a000c0078007002600441d383a50756111422384490886110423184fd09f213dc27a8017003609e413d8289051a0a440218239046a088410d8317041a0c240ff85cf027617641cd839f0782104c135826f04e609f40a4814d053e05540ad8161055605bc0bb817f030e063c15f82c705a206cc0de81c703a2076c17a81eb0bae0a2c2d5830105fe023c0f681fd01660bdc183809703ba082c0e983150392086416f821f0502088c11285dd047a0f4c1e783bd0a9d175e000800b00120054001800f000e004c00883a7074a0eac22384490886110428a84fd09f213dc27a8017003609e413d8289051a0a440218239046a088410d83170b9e04ec09f8141028613a42ec839b073e0f04209826b04de09cc13e8149029a0a7c0aa815b02c20aac0b7817702fe061c0c782bf058e0b440d981bd038e07440ed82f503d607cc0fd830509de116c2eb828f061e0c34183831503fa086418e81f5043e07b4111832705ee089414b81dd072e074c14981c9095a0b7c14085dd047a0f4c1e783bd0a9e025c06981030166039c0898083017a03b42ba855b07da0fbc2b945d78002002c00480150006003c0038013074e0e941d584470892110c220851509fa13e427b84f504f209ec144828d0522010c11a82210b9617641cd839f0782104c135826f04e609f40a4814d053e05540ad8161055605bc0bb817f030e063c15f82c705a2175c1a2832f04da174c25d848f04fe0b640df81c903a6077417b81ed03ea07f4183820b062a086418e821f05260c9c1cb82968baf00040058009002a003c00884fd09ea005c020823904ce173c09f8141028613a42ec839f078209d41fb848d0ada026c06d81170166039c0958083017a033408f85750b8a0fb42b9843d07de156a2edc0010016002400a8003001e001c009801107560eec22284470892145427e84f909ee13d4020800d05120a34148804304ce08d4110821b062e083418481ff03ee07bc17c81df03aa072c0e085cb0682173c09d813f028613a42ec839b073e104c0da82db037e0b840e482e70502074c0ee82f703da07d418081fd05160c1c277845b04160c3c18a828f04320c74241821f04460c9c113822b052e0e5c1bd837706f20a4c25684bb0bb602cc040856507ce175c14184930b6a038c08780e7022602fc06480cd01fe16b42e285bd087e12bc2c045d78006003c1dd8017003a00a4020823904ce0d4412783470a6e148c1af823f04fe12bc2af85bd026204e409b45d38022005c00d80410472099c2e7813b027e050c27485d9047a0f4c1e783bd0a9e034c09780e7027202ec09a857108fa16d22edc0010016001c0098011088a010400682670b960d042e7813f028613a42ec8413014602ac05680af016216b42d785bd0b8a10ac21f85808bb300040058009002a000c0078007002600441d483a70756111422384490886110428a84fd09f213dc27a801700360104006827904f60a241468291008608e413382350442086c18b820d061207fc0fb81ef05f2077c0ea81cb038206dc2e583410b9e04ec09f814309d209a40a3814b029a17641d683af07920ed41d083c3082a09c4137827304fa0a7c16a815505960a94161816303260ab40c58171030605e40bd818102e60624157819102ca0b0415382c902ae0b4c15081b5053606fc17081c90502074c0ee82f703da07d418081fd05160c1c27584ef08b6082c187831504320c7410f8223064e089414b85dd072e0e5411e83dd05260a3c2b884ad097602ec08380e70226034c07280f501fa15442de85ad090a12c42c045d98002002c00480150006003c003801300220ea41d283ab088a111c22484430882145427e84f909ee13d400b801b005209e413d8289051a0a440218239046a088410d8317041a0c240ff81f703de0be40ef81d5039607040db85cf027e050c274826b0532053c0a8815502b605842ec829d0bb609cc155816f02ee05fc0c3818f057e0b1c2e983b107660f841db841704e209f415282d502c60b2c16181930316060c0bd81730bae06d416d81bf05c20724173828103a6077417b81ed03ea0c040fe828b060e13bc22d820b062a086418e821f04460c9c112822b052e17741cb839506f60de411e85d505260d4412783470a6e12b41af857504fe02f425780e701ae157a2e9c009002a000c0078007002600441d483a707560eec22284470892145427e84f909ee13d400b801b003a00a413c827b05120a341488043047208d4110821b062e083418481ff0b9e04ec09f814304de0a840ab815d02c60ab42e98171036605e40de8181038e06240e8819103b60b0417a82c903d61734230828b06020bfc0f681fd05ee0c1c0ee820b061e074c18a81c905ca086418e81bf05be087c0da82d90502088c19381ad044a089c115829705960e5c1ca837b06ee0de41618293051e064c25684830316060c0bd81730bae09c41f385dd047a0f3c1de85d506a2093c1a385370a460d7c11f827f0ab6121407685530226040a2eac5cf02760a0c20f85d48bbb000400285cb065209b419883330696147a2edc0010016002400a8003001e001c009801107520e9c1d58445088e1124221851509fa13e427b84f5008209e413d8289051a0a440218267046a088410d8317041a0c240ff85cf0276)) (q (ReplayFast.packedGroup 3 0xb440d981bd038e07440ed82f503d607cc0fd830504120c4c10b821d0b9e0e54130838106e20da414b8545064a0c9c02682250466087c02c8219009e0c54105830703fa07d40f682f703ba074c0e482df05020dbc2a1836d06d61474198823d0a3d173e000800b00120054001800f000e004c00883a9074e0e941d58443088213dc27a827904f60a242e585cf027604fc0a185d907360e7c1e0841304d609bc139827d0292053414f815502b60584155816f02ee05fc0c3818f057e0b1c16881b3037a071c0e881db05ea07ac2e885db05a60b241608191031206040bc817105660ab40b1815d054a055c13882a107ce) (ReplayFast.packedGroup 2 0x40058009002a000c0078007002600141d383a50756111c22484430882145427e84f909ee13d400b801b007609e413d8289051a0a4402182390b960ca42ec839b073e0f04209826b04de09cc13e8149029a0a7c0aa815b02c20aac0b7817702fe061c0c782bf058e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x2000000000001001000000000200000210000082000000010400800181000240 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000001001000000000200000210000082000000010400800181000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484f30029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4c002801107520eac19b833f088e11242318393070e005c11c8545009a016402985cd02aa174409d813f0282050c19e852b06720fd419d85e307620ecc1f083b704e20a940b182ad02e20ad40bc827503020fac0c4856b0576026c06d82770166039c042808f012602f42bb85ab09fe170c27484ef0ae9178e00580090006003c0038013000a00441d383a507560cdc19f84470892118c1c98387002e003411c8545009a016402985d1027e05040a1833d0a560ce41fa826f0bc60ed41358547053201ec096814f016604e4150809b0266055c2d5815d08b6058c2b582ad056a09d22f1c00b0012000c00780070026001400883a907560cdc19f844708920e4c1c3837f002e006c11c8545009a016402985cd02aa174409f814102860cf4295833904e2178c15282a7075e058c0ab82ad054205c415a829b02f209d40c083eb0bb20624077819102260b0408181a305a206cc0de82df038e0b9414081d10bba076c2e785e905ea0a0c11e81eb0aa207cc24381fb051e0c3418245e78002002c001800f074e0e941cd839f078209ac13785e7029117ae0008009002a000c00780070026001400883a7074a0eac19b833f088a111c224844308820e4c1c3838306fe010400682670a8a0134038805900e6014c036851b0682174409d813f0282050c19e852b07ea132c26385db042e0c64189829304120c2c182828f03f6120c17e828b08b612fc25d84910ae202ec08380e70226038c07280f501fa16bc2de85ad085612c42c045e78012000c00780070026001400883a907560cdc19f844708920e4c1c38545009a016402985cd02aa174409d813f02820cf4295833904f20b0c0c9818b030605ec2f382710bc60a941ef816304ea0ad415645e780020024001800f000e004c0028011074e0e941d583bb066e0cfc2238449088611041c98387003a00ac0188545009a0174038805900d601cc029805f00c201b428d85d1027604fc0a08143067a14ac19c833b07ce179c0c4818102f205c415982ad04ea058c1ef83eb0bb2057404d80ef02ae02cc08982a10112023c081829b0bd609b42f48331069e0d0c1be82510bba148c140823f0a420b7c16e825705ae0b9413f8283083a10842e945eb802e006c11c85d1027608f41e983bd0a9d17a60048003001e001c009800507560cdc223844907260e1c2a2804d00b2014413683310a3d179e00080090006003c0038013000a00441d383a507560cdc19f8445088e1124221844107260e1c1c1837f002e0104006823904ce1514026807100b201cc029806d0a360d042e8813b027e05040a1833d0a560fd419d85e503220aec160827703460fbc16881b3037a0b7c0e382e5050207442ee81db0b9e0bd414181eb083a07cc17f81fb05160c1422d8209061a0c4c147831b090612442498293097e12ec2da80ad01c6043c05980e7022601f405f80c901da15242d6855f084212c42c045e5801200541c98387008608d410f8323064e0a5428a82968bc70024001800f000e004c002801107520eac1dd8337067e111c224846307260e1c00b82390a8a013402c80530b9a05542e8813f0282050c19e852b06720fd41388565054a020408281630166044c156809b01f60ad42d5827508b615aa2f0c003001e0ea42e6815503320afc0c8827903120ff40c0827102f20a940b882ad02c5177e00480150006003c0038013075211242e6815509c210dc21c85d5052209c413c8217054a0c4c0b18209055a0c140b881fb02f207cc0c081eb0312078c0c881dd0582074c0d181c905a20b7c0d945d7833a175a2eec0090006003c0038013000a0eac19b833f088e11241c98387002e08e42a2804d00b2013c02985d1027e050419e852b06720d341a5851c8bb7002400a8393070e010c27a850b052a0a5c19383208bb30024001800f000e004c002801107560cdc19f844708920e4c1c3801704721514026805900a6174409d813f0282050c19e852b06720fd41ef856a8baf0024001800f000e004c00283a907560cdc19f844708920e4c1c38545009a016402985cd02aa174409d813f02820cf4295833906760f541f8827504ee0acc15e8179031606040c1818902f60aec15a82c3055a09e40b183fd054a09c22eac009002a0e4c1c3804309ee143414a8297064e0c822e9c015001e005c11c85d10276174c281847b0a92033c07580e70226030408685d509aa133c2c845d58006003c1dd8027006e09742d485910496163a2e9c009002a000c00780070026001400883ab07760cdc19f84470892118c1c98387002e009c01b823904ba1514026805900a6174409d813f0282050c19e852b07c60fd42c98597099e092c2c780870182042c08d80b301ce044c095809d013e033c07080f1024215242d483f107b60f5c288850b0b5615942b9845b08020f9c2b884a90ae917460a2824d0279173e0048003001e001c009800500220e9c1d583bb066e0cfc223844907260e1c00e80290a8a013402e805900d6014c02f806100c601941ac8367049e0d1c29b852306c60d9411f85210a4e149412183cb027e14ac19d81408b9b00040058003001e0e9c1d28151029e17340a3826907360e7c135826f02920a7c0a645cd8002002c001800f074e0e940a58299029a09ac14f83a104dd172e004801507260e1c02184fd0a220a5414b83270641) (ReplayFast.packedGroup 6 0xb4c0d285d704d2051c2ef827907f60fe421c826f04d60a2414c82f5029e076c15081d102ae071c2ec81bd034606cc16845df8006003c1d582c10bbe068c14482d105ea06cc0ed81bd03a2071a2e5c0090006003c0038013000a0eac19b833f088e11241c983870a8a013402c80530ba204ec09f8141067a14ac19c833b03220ae40c4827703020fcc0bc82b304e917a60038013088a11240f981fb060a08242f482910936172c145821705fe08440fe820b060d17a600080090006003c0038013000a00441d383a507560cdc19f8445088e1124221844107260e1c1c1837f008200341338545009a01c402c807300a601b428d83410ba204fc0a08143067a14ac1fa85e504320c54189820b061a0c6c183828f052607f417f828b08b6124425f84bb0b6a038c08780e7022602fc06480ff0b5a16f425884af0b01177e00480150006003c0038013000a0ea41d58337067e111c2248393070e1514026805900a617340aa85d1027604fc0a0833d0a560ce419d84e1086e17541488271042e0c4c152820902c60c1415681fb02e207cc0bc81eb0302078c0c481dd03a607240df81b505a6069416181930576062c13b818307e605ec15a82748bcf00040058009002a000c007800700260ea41d383a5088a112422184410b9a05542f384d309c210d421984370872134426785d5052209bc135827104f2085c18982a50412058c182816903f605bc0f9817703d605fc0f1818703ba063c0e981c9037e06d42ef82730896117c20c83c1051609f413482fd028e07a414c81e1029e076c15081d102ae071c0de85e903660b440d145df8002002c0038013088a110c156817102f206040c481910582068c2ef827d08c2104c145826905fa051c0f4829903c2053c0ed82a103a2055c0e382a7037a05940d982af035605cc0d2817b0586060c0c9818a8bbf00040048003001e001c009800500220e9c1d283ab066e0cfc22284470892110c2208393070e0e0c00b82390a8a0134038807700b201cc03c805300aa01b403a851b0682174409d813f0282050c19e852b06720fd42ef82d305a20a040d281b30bba0b0c0de85cf0326071c296818b03a20bac297818303b60d5c0bd81e1050a0ad40f4842504ea07c417e83df07d615ac0fc828b01b60c0c25180e7040e030c18885a1063212c414945e780120054001800f000e004c002801107560cdc19f8445088e1124221844107260e1c1c1837f002e010411c82670a8a013402c80530b9a05540ad81610ba204ec09f814102860cf4295833907ea0a242f384e509ce137c24c84970936172c13c827d04e60a2c10b82ab042205bc1058177060e05fc0fe818705fe063c0f582bf05ea06840ed82cf03a206c40e381bb037a07140d981cf05a207640d182f3058207a40c882fd031207ec0c0830502f2082418682b3041e0a3c13a831909060fac2b58293022e12dc09581270b81179e000800b0006003c003801307520e9c1d284450892110c22085e504320a4418a820b060e07f40fa81ed05ee07740e981c9037e06d42f382730896117c20c83c107860f14145827d04d209ac13782ff028e0a640f5814f05ea0a840ed815703a205740e38163037a05a40d9816f05a205dc0d1817f030e063c0cb819f059a06bc0dc81c3039a075c17881e705f607e41818207062217a413c83fd0bd609c40f482a705e605940ec816b039e05c40e28179037606040d88189059e06440d081988bd30024001800f000e004c002801107520eac19b833f088e11241c98387002e006c11c8545009a016402985d1027604fc0a08143067a14ac19c83f5057e0b040d08191059e06240d8818103760b740bc82e3050205c415985dd02d609d42e7816507be15ac141815f054e03bc0ac827102260a8c081829d0bd208f41de841f0a9d179e000800b0012000c00780070026001400883a7074a0eac19b833f088a111c224844308820e4c1c3838306fe00d402082670a8a0134038807700b201cc03c805300aa01b403a851b068217340aa815b02c2174409d813f0282050c19e852b06721794155816f02ee05fc0c3818f0bc206842f3845308ae11642308413082a105c145826904d609bc17f8147053207ac0a782f50542076c0ab81d102ba071c0b181bd055a06cc0b881ab02f206940c08189032217640d181a9036206ec16e81c505c60a040e782e90bba07642e782f3050614b40f4852f0a620bf412d835708de07ec1428305084a08241868313051e085c18d84830926176c1498279097a0b0c2cf81930186062c073818301c605ec2da82b5096e09d22ecc003001e0ea40cd82c1032609e40c583fd030609c40bd82a702e60abc0b245e78012000c00780070026001400883a9074e0e941d58337067e111c224844307260e1c2a2804d00b2014c2e681550ba204ec09f8141067a14ac19c827d05a60b3c0d281b1037607140e781d905e607a40f881f90606081c18885eb04f20b0c0c9818b030605ec0b982af02ca179c1348147029617642f183df04ea0ad4156816302ba0a940ab8271076e0ed4137826b0542053c14c45d98002002c001800f000e004c1d383a5088a117c1e183c5051609ac13782ff053207ac0a782f50542076c0ab81d102ba071c0b181bd055a06cc0b882d102f2068c0c082c1032206222f1c00b00120054001800f000e)) (q (ReplayFast.packedGroup 4 0x136426b849d08d611b414a8297051209e4148827d05160c9c16783210362085c0dd8313038a08240e7820303b207f417982ff03d207ac17e82f503f6076c10081d1040e0c2c0e38311051e06f418c848303660a4c16881a3058206440c4818102f20acc13a83eb0ad612dc07785b50226043a2e5c009002a000c007800700260eac22284470892110c1c983870086174409d83db08f6172c2f2828d09f2143c26c84d7093a11ac2368295052e0a2413c829104fa0a2c19382c10642068c10b82d1062606cc10481bd0406071c0fe81d105fe076c0f582f48bcb00040058003001e001c00983a7074a0eac22284490bca08642f484610932104c20a841705160a44134826b04de0c540a382990416053c18382a103fa055c17f815d0bb207ac0b181a3055a06a40b881b102f206ec0c081c50312073c0ec85db04f2175c16181a5035606cc0de81c703a2076c0f082f503d20a2417e85d503f6085c18283130411175e0048003001e001c009800507560cdc19f844708920e4c1c38545009a016402985d1027604fc0a0833d0a560ce419d81930576062c13b818307e605ec15a82748bb7000c00783ab0872176c144821705e60c4c0f4820905fa0c140fd45e98006003c0038013074e0e941d5844304fa17a40f581e303ba074c0e481bf036a) (q (ReplayFast.packedGroup 2 0x179c14645cd800e004c22385cd02aa056c0b082ab02de05dc0bf8187031e17840d085cb0ba2179c14645d180120054001800f000e004c002801107560cdc19f8445088e11242218393070e0e0c1bf80170082010c11c82670a8a013402c80530ba204ec09f814102860cf4295833907ea136c26e84f90a1e) (ReplayFast.packedGroup 0 0x16001c009844708821734139844d08d2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x1001000000000200100200000082000000020400800181001240 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1001000000000200100200000082000000020400800181001240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 1 0x2000c007800700260ca419683a7088611040068045046e0e7428b85190b8d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x80000000000000000080002240 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000080002240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x57c0ac82a30bde09f42f882a102ae05740b18169055a05bc1398177078205fc1348187028e063c14c82bf053a068413682cf0662147c0d8834b05ba0a022f8c00100160024001800f000e004c00283a507560cdc223844908820e4c1c383ad04d605242a2804d00b201440a7829b053209b40a383310a3e09a41a583c1050209cc16e82ab036205bc1678177034205fc15f818f030d17be000800b0006003c0038013074a11041d6826b082610641348273028e0ab414c8163029e05740ab82a08bdb000400580090006003c0038013000a0e941d58337088e1124221844107260e1c1d6826b0a8a013402c805103520b440d8827d05ba104c20c828104d209cc0a382af053205940af815905460a7413683310696147a2ebc003001e001c00983a70756110c2f2827d05a2068c2ea826f0bd205c40bc81810312064416085d704f210e414445d58002002c001800f074a0eb413583fb073e09e413485d5028e058c14c82a5029e05540a845e98016000c00783a5075a09ac0a4814d053e17a40aa81630549175e0048015000e004c2228393070e010c0cc82c1034209e416784f50a1606c414a829703760c9c0e28321039e085c0ec831305e608240f4830503e207ec0fc82fd06060a2c10385d7062117ae001800f000e004c1d5844507060dfc2e881e103d207c40fc8303040e0c442ee828b0bae17ac14482f503d607cc0fd830504120c34189828f063612ec14945eb801200541c98387008613dc2868295052e0c9c19045d787060dfc10b831906260a4c18584bb051d177617f81eb0bb917a6000800b0006003c0038013074a11041d6826b02d60ab40b28273054e0f040ab82690542051c0a782988bc7002400a8003001e001c00983ab088a110c1c983870086066c2f181a304fa06a423081b1051606ec17f81c503d6073c0ec85dd03b607440e381bd036606ac0d282c304f213d42858439052a0a5c144832705e60c840f4821705fa0c4c0fd82090609177600480150006003c1d5838703c20bd40f482890bba13dc14a45db8002002c001800f000e004c0028011074e0e941d5844308820dfc1d683d907a211c400b804104d608e413381730bca09f416981a50bb609e42f38273055e059415381570bd209bc21a839f051209a40a38299029e05442eb815503660a940de8163038e0ab40e882b503b609d417a856d03d603bc08b81f3022604ac0fd810f023e0c142ad830d084616bc14745e98002002c00480150006003c0028011074a0eec1c9838706fe0eb41ec83d108e2005c020826b02920534021823904ce0a7c1508155029e0a9414c8163028e0ab41348171056a0e7c0bc8275030215b40c4809b01de045c0c880b3022604ac2ec8081021e047c0d985650ab606f427b850d0846071c14a82970b5e0744193828f03b60c840f0821703d20c4c0f8830b060607e22f3c0010016002400a8003001e001c009800500220e9c1d283bb088a0e1c1d683d907a2005c135823908be0f041e2828b04d209bc0a38299029e0a840ab82a702ca05ac0b882b502f209d40c0856d0312026c0c880b3058202040d1856505a213dc0d98295037a071c0e881db03c217740f445db8002002c00480150006003c0038013074e0e941d5844508820e4c1c383ad04d605240a6804309ea142c1fd8439052a0a5c1378289064e0a7c1908155042e0a94189816304120c140fd85db04e6117c1e0828b04d20bf40a381e905320bcc0a781d90542073c0ab81c5054e06ec0b281b102d60b3c0b881a102f206640c081910311176e002801106fe0f641e88471002e010411c8267055a05c415a817904ea06042b6818901de045c0c8811302560664087811f0342156c2ed8423036216bc0dd828f038a0c2c0e7830303b207e417981f103d1178e0cd85e303451796000800b0006003c0038013074e0e9422083ad04d6104c20b841904d209bc1398147055e0a640b2814f054e055c15045e385a20b4c0d981a5037a0b0c0e3827903a2177c0ed45e180120054001800f07560e4c1c3804303c60bdc0f5828903e613dc28681fb052a0a5c182832704120c8410b83128bbf002400a8003001e0eac1c98387008613d42858439052a0a5c144832705ea0c840f5821703e60c4c0fd82090609177600480150006003c1d5839300860bfc17e81eb03f60bd41828289041214341898297042e0c9c19045db8002002c001800f000e004c1d28443075a09ac0d482cf034609f40cd8413032609a40c5814703060a640bd814f02e60a84157815702ca0a9a2ecc0010016000c007800700260e9422183ad04d60b0416181a303260b440c5827d0306104c0bd826902e6051c157829902ca053c15381570541175e0058003001e001400883a707760eb41ec83d1002e08e40a88155054a058c2ea826f0aca0a84040815701660a9c04d81650ada05ac15a82748bab000400580070026110c22083c5082e09cc13e82ad05a205c40d18179058206040c881888ba7001c00984450892174410c81f5060207f414583070936082c18a82908ba3002400a8393070e010c11a821f06460c9c14a8515052d173e004801507260e1c02184f90a1e0a5414b83270641173600a8013000a00441e883ff09ca138c2ba45cb8016000c00783bb075a005c01b800d047209742a580b701ce035c06c85690ab5) (q (ReplayFast.packedGroup 6 0xeec19b833f088a111c2248393070e0e0c1d680410086099c2a2804d00b2014c2fd814102860cf429583f50582068c0d481b1037607140e781d90bba0a4427284e709fa144427084df09360a5414b82890aca0a2c19382f301020c840f480b305fa02bc0fd85c1060a0a4c1048319041d1776000800b0012000c00780070026001400883a7074a0eac19b833f088a111c224844308820e4c1c383ad07b20f442388017001a08e42a2804d00e20164039805300da146c1a085d1043217ec0a08143067a14ac19d833907ea0c542f0820b03ba0c1c0e981fd039206fc0da85e303260aec0c58277030605ec0b982b50bca09d413e856d05a2026c06d81b30166039c0de807b017e03240e381d103b6177c2ee85e70516151c1f785db084a12842c085ac8b9b00040058009002a000c00780070026001400883a507560cdc19f84470892110c220846307260e1c1d683d907a20ffc00b814504d608e42a2804d00b2014c2e88219042608342fd81410286093419e813b0a560cec19c83f507620ecc1f083fb086a0f1420b839f0baa09e4144827304fa09a40d98147037a0a640e3814f03a205440ed815505ea0a940f58163055a05c40bc81810312173c146830903fe174c0f682f703ba074c0e481bf036a0b4c0d282c303260aec0c58277030605ec15a82750ada0fcc04d80db0166039c042808f017a15dc2bc85cd0aea144c2d584ef0b91173e0038013088a112424e846d0b9e0a44145821705fe0c4c0fe8209040517fe00580090006003c0038013000a0e9c1d58337067e111c2248393070e1514026805900a617ec0a08143067a14ac1fa85ff04de0ec41d983b70b9517fe0058009002a000c007800700260e941d58445088e11242218441075a09ac0a4814d053e05540ad81610bfe0a3426c84d7093a11ac234846d0b9e0a2413c829104fa09cc14582170626082410181fd05fe07ac17a81db03a2071c0de85f103660a84168815703460574160816303220ab40c48171030205e22ffc00b0012000c00780070026001400883a9074a0eac19b833f088e11241c98387075a0f641e88017001a09ac11c8545009a016402985d10432084c10685fb0282050c19e852b06720fd418481ff0ba607b42ff8269028e0a640a782a102ae05740b1816902de05dc0bf8187031e17f414883150bc2082c0ee830703a607f40e481bf036a178c0c9818b030605ec0b985f504f20ff4138854b0bd202dc15a80e704ea036c2b645f58002002c001800f000e004c1d483ab08860afc0d085f504fa105c2f285f704e210dc14445f5800e004c2228441059e06c42fa81c703a2076c2ee828b08be09cc2fc82af054605940af81588bfb002400a8003001e001c00983ab088a110c1c98387008613f428884e109be126424d8295052e0a2413c827d05160c9c15f83210342085c16782110362082c2fa8307038e07f40e882ff03b607ac17a45ff8002002c00480150006003c003801307561114224844308820e4c1c380430782104c139827d0bfe0a4427e851109c2137c24d8295052e0a2413c828b064e0bdc19081dd042e074c10881c9041606fc18381b503fa0b4c17f81a503d60b0c17a819303b6062c0e88183038e05ec2f885fd05420ab40ab816302b917fe00580090006003c0038013000a00441d483a507560eec19b833f088e11241c9838706fe0eb41ec8471002e0074015804104d6052411c82670a8a013402e805900d6014402980610ba208642fd814102860cf429583f5062a178410581dd060e074c0fe81c9037e06d42f181930316060c0bd85fd0bd20ab41388163077e0ee41fe843702ba09e4144815705420a6c2f8826d038e0cc40e8851f03b60df412882f50a4607ac11f81f30ab607ec076830502260c3408785af051d17f600580090006003c0038013000a00441d58337067e111c2248393070e0eb41ec83d1002e003411c8545009a016402985fb0282050c19e852b06760ce41fa8171056a05e413a81810ada062406d81170576039c0958277016e047c1f7854b077e0ee42ad45fb827e04f22fcc0090006003c0038013000a0eac19b844708920e4c1c38545009a0164028814f053a0a8413681570662057428f816306960ab4140817105be05e40d9818105a206240d182c1032117de0058003001e001c00983a508860eb41358269028e0a640a782a102ae05740b1816902de05dc0bf8187031e0afc0d085f7037a06cc2f681a3058206440c4818102f205c42f7827d059e17d40d845f780160024001800f000e004c002801107560cdc2228447089211041c9838706fe0eb41ec84710056010400682670a8a013402c8051038e0b940e881db0bba0bd414581eb08c2117c0f982730a8e07ec157807b060a0594059830d02be02b414781590b6a16bc151849504a20a74141826d068e147a2fac0090006003c0038013000a0eac19b844708920e4c1c38545009a016402881bd05ba06cc14082d103460b040c88189030205e40b8816b02ca057c0ac82a3053a09b4198834b0a3d17ce000800b0012000c00780070026001400883a9074e0e941d58337088e1124221844107260e1c1d6826b029205342a2804d00b201442f581db03a2071c0de81b30bae09c41e783b707fa09bc13c829f02aa056c0b085ed03460b040c88189030205e40b8816b02ca) (ReplayFast.packedGroup 4 0xeac222844907260e1c02185eb052213f428884e109360a5414b828905160c9c17a832103d6085c17f821103fa082c18345eb8ba208642fd8315041617ac18381fc8bff002400a8003001e001c00983a70756110c22084d909ae11ac23485cf051209e413e827303d6078c17a81dd03b6074c0e881c9038e06fc0de81b503660b4c2ea81a504de17642f4819102e206240c081788bf7002400a8003001e001c009800500220ea41d383ab066e0cfc223844908860e4c1c380170036009411c8545009a016402780530bf6050419e852b067217fc1e7823d04e2147412485cd04de17a40b88179030206240c881990342177414684d909ae11ac2e7828904f209f40f582c105ea068c0ed82d103a206cc0e381bc8bbb002400a8003001e001c009800500220eac19b833f088e11242218393070e0f641e88017003a051401e82390a8a013402e805900d6014c03385d10432084c10685fb0282050c126833d027614ac19d833907ea0c240ff85d303da177413c84cd09be132414883150bc2177c10581dd060e074c0fe81c9037e06d42f181930576062c13b818302f605cc15a85e504ea09f42b683f3059e026c0d880b3037602140e285770af6073c11f842904c60bb4143835306b60d8429e45dd8016002400a8003001e001c00980050756))) (q (ReplayFast.packedGroup 3 0x17fc13883cf076e0ff41378279053e05540ad81610bd6076c0e881c7037a06cc0d581a50586064c0c5818302f605cc2f681a3058206440c4818102f205c42f7827d0be20a840ab815d02c60ab4139849705220c5410585f3060e07f22ffc009002a000c007800700260e9c22384490ba20864109820d0bf617fc146830903fe174c0f685eb03b607440e381bd036606ac2ea81a504de17a40b88179030206240c885d904f2137c14883150bae1784105817303ba0c1c0bd81d303fa060c0e4818b037e064c0da85e28bb3000400580070026110c22085d9058209cc0d1841905a209f22f5c009002a000c00780070026) (q (ReplayFast.packedGroup 2 0x9ac0a4814d0bfe09c41e783b707fa10dc137827905120a7c0aa815b02c21744146846b08d2173c13e827303d60bd40ed81d1038e06f42f881b305420b440ab81a302ba0b040b18191055a06240b8818102f117460058003001e001c009801107520e9c1d28449088611041d6826b029205342e882190bf6) (ReplayFast.packedGroup 0 0xb0006003c003801300220ea41d383a50756111c2218441075a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x1001000000000200200200000082000000020400800181001240 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1001000000000200200200000082000000020400800181001240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x283cd0021)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x200000000000000000000000000000002000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x127c2ee8559038e09140de857b03660b5c26182d10b6e068c21782c104fe06441a281890ad6060413a81790565173e000800b00120054001800f000e004c00883ab088e11242208017003a051401980410516010c11c8267046a088410d85cb06560d042e68143049a1034207813b081609cc156817102f206040c481910b9e114c22a845708b211ac24c828d05220c5c106830903fe0c040f685d508120f9c1fe84370afa09e414480a10212048c16082f70166044c09581a303ba022404680ed022a04740d481d30ac2156c0d881c904b210c411f81bb037e07140e781d905e607a417e81fb060a08241898217043a176428485150bba071c17181bd05ba06cc16b82810356069416181930316060c0bd8173055e05940af815905460a742f0821906360c54105830d060e07f417f81eb05ea076c17682e9050e0d6c2f1822306420a541c58391071a0a4c25885d3050a14ec034806b00b5178e00080090006003c0038013000a00441d383a50756111c2248443028a010413385cb06520d042e6824d0276102c114822f0462174c149838b070a0dd42a2828f0a7a14fc03880770a0a0d8c1b0807300f20a0c13f806f00ea122429c852d0b660d5c23785328bc300040048011028a00ac02182350b960ca41a085cd049a04ec205821f0646088c14a8229071e0e342998535069209441a5828304da107c1e785568bbb0004004828b008608d411085cb06560d040e882eb03b60bd40f582ff03fa0c1c105831504320c7410f832304460a54116838b07220e3414984b10a760a122ecc0090006003c1dd8019028a00dc021825d046a08842e6824d0276176414b8397072a0ddc1bc83990b52177410f8223044e08c42918331068e08ec2ef826d053a0a8c0ac815f02ca0abc0b9817b0306062c0c982c3034a06ac0d982d9037a0b7c0e382e505020bac14185d30b2a0a4c249831d051e0c5418645df8022005c0a282390b9a093409d840b079e153a2eec28b04320c6c18a8293041612bc18381fd05fe07ac17a81db05da07441748287038e06f416e82d7050209fc2e9836100ae14f402c804a8bb3000c00783bb028a00dc145804304ba1734126813b064a0c9c1178231043e086418d831504160c3418381fd05fe07ac17a81db05da07441748287038e0b8c1ad81bd05ba16a416b82810ba60a4c1c28375051e14f41b18361050609fc24484930b31175600480150006003c00883a90776051402082670b9a050c126840d081e04ec2058271054e0594157817302f6060c0c581930336068c0d481b1037607140e781d90baa101c2be80a1021202cc089808101da03dc07f85db0bb213dc27a85648bb7002400a8003001e0eec286850b0ac9176600080090006003c1d5801700560a2c02182390b960ca41a085d104320c54105830703fa0bfc0f581e303ba074c0e481bf036a06b40d385d9037a0b7c0e3828103a20bac0ed81e105ea07a414482fd087207ec13c830505860b14104830d034a065418981ab031a085c18d82d9030a08740be82b70bae0a5c1928327045208c4190829507160e3c1c682930a6a0df4128834d0ba6161c13f45d980020024001800f0756005c015828b008608e42e58329068206cc16b81ab034a0674161819504f2063421c8185051205f417982f5056e07a40ed82fd03a20ba40fd81c7060a0b74104830d05020c4c10b831b043a175c14b8325064e08a41188321052a0e2c1c7838d052614d41be8251069a174c2c3827e8baf002400a8017008208e413385cb0b9a05040a1840d072e0e541bc84c505260a3c14a8321044608c42e98561094216f425b84b904ea0d1413f45d3806600dc12e8259096212bc142827f06ae0d342a045d58002002400a8003001e00141d5828b0b960ca42ea84f50a1610e42e8828904320bcc18a81e904160bf418381fb03fa0c1417f820903d60c4c17a821703b608740e881c7037a0b740d98281035606940ce8195031a06140be81750562059c154815905460a74136833106660d2c28f822504460c941908297098a0a522eac009002a000c007801107760514020828b04ce17340a1824d081a103c09d840b04f20b0c0d281ab036606f40e381d103b607840f482fd03f60c141048313042e08742ea857f014202cc040856509ee14342e945d58002002400a8003001e00441d583bb028a0104006828b0086099c11a82210b960ca42e68143049a103c09d840b0a0211fc20285d309ee0a242b282f505ee02040f581dd01660bfc0e98095013a02b40fe81c90a960c1c0df820b061e06d416c8315035a086418e81a7043e0b141938195052e06341cb8395030a0a4c147817d09da0adc2b885b507d612e413a834504fd174e0008009002a001414585cb0652174410c831504160c1c0fe82ff03d6078c0ee81d3039206fc16f81b5050206b40d382c5032a06340c2817d02ea0ac40b382a902b20a8c14e826d06620ccc1a5851f044a088c1928321052e131414a45d1801200540218235043e0c8c1938295098a0a5a2e7c00b00120054001800f000e004c00883bb08c60514020800d04ce17340a1824d081a103c09d840b0a8e01ec074812d0166044c09c80a1020a04cc2bf857d099a10242b284e109b216aa2e6c13f0279172e001800f000e004c1d383a5088611040068045046e0e7428b85190b8d) (q (ReplayFast.packedGroup 6 0xeac2218441002e006c0a28041051608e413385cd02860934206840f0276102c1348147029605342e783ad075e0f241da83f908660e841e1841504e209e4144826f04e6177413e829f02aa0a940b182ad02e205e40c0818903220b040d182d1036606f40e381d103b60bd40f582ff03fa080c10485e3042e08742ec85d10bca08641128213041a17840ff830103da0bdc0ee81d3039206fc16f81b505020b4c0d282c30326062c0c1817b02e60abc0b282a702ae0a8414d85e7080e08f42be854f024604ac08a45d98002002400a8003001e001c00980110776111c2248463002e00740a2802f006a00dc020800d0516010c11c825d04ce08d4110821b0b960d042e6814102860934206840f0276102c27984fd09f20a4414685ab062e0c1c04780c7041a082c18780b301ce0c2418a8099013a028405180a7015202b405780b101aa07fc10c831d0afe0c0410f847f082207b4111832705ee08c414b81dd072e0e541bc81d305d60a4c14781c909e213b40df82df0ae217142d985b505b20a041f4825b0916174c2d285830abe16fc12a859d047e12ac2ac45cf8002002c00480150006003c003801300220ea41d283ab088e1124221844108c6005c01b80410516010c11c825d04ce08d4110821b0b9a050c206840f04d60a640a7815102aa173c1d883b3076e0fec21a83c5082e09c413c828904e609f41528163055a05c40bc81810312064416081a305a206cc0de81c703a2076c17a81eb05fe07f410182090bb6101c2f18217043a17742ec84f309fa13e4148828d0b560c5c183808f041a082c18780b306120c5404c80a9016207fc10c831d0abe0c0410f81ed064e0bdc14b81dd072e0e540e982eb05260a3c0e484f1096213b416f82850b8a0a041ab85a48bbb002400a80070026004423181450082099c2e68143049a1034207813b0816144428785010b5615fc04780b30141176614585d10bca08641128213041a17840ff830103da0bdc0ee81d3039206fc16f81b505020b4c2f381a5053a0b0c0a9819302ae062c153818302ca05ec0b982ae8bc7001c009844708920844189820b05220c1c24e828c8bc3001c009844708920814184820b051a0c5424e82908bb7004400b8145008208e413385cd02860934206840f0276102c2be855b0212044c07645cf8002002c001800f000e004c00883a9074e111c2248443028a0104145804304ce08d4110821b0b9a050c126840d081e04ec205826f0542055c0ae816302d205bc0bb817f030e063c2e7844b089a1144234849708320a34148827d062e083418481ff060207b42ed85e10bc617442ec821903d20c5417e820b03f60c1c18281fd04120c3417f831303d6085c18d81e3043a07740e981c9037e06d416981a50bba10dc21c827104f20a9c1618165032605ac0c58171030605e40bd818102e60ad40c4816d0322059c16082a90346056416882a303660b6414e81bd05be071c172828105d6179411285e7080e15f40848123022604ac07680ff022a175a2f3c001000a172c194826d06620ccc1a5851e8bcb002400a8223064a0c8414b84c50529177600a8003001e00441d483ab002e0514020823904ce172c2e68143049a1034207813b08160a242ee82f504e2076c15381d102ca071c0b581bd02e206cc0bc82d10302068c0c4819b0322064c0cc82c10316068413c8183059e13340bd81b105ae15fc0b982b503760b74084812302da07141718281022604ac0b382e901da03bc07f811505520564151829d0bae101c136832f0ad609d22ebc0010012004400b81450056010c11c85cb06520d042e6824d0276102c2eb8297064a0c9c1148321052a0e3c1c6853504a20d441a5828304da107c2aa45e380120054001800f00220eac0a2804104ce17340a1824d081a103c09d840b09ee13d4278828904f20bdc0ee81d3039206fc0da82d3034a0b0c0c9818b030605ec0b9816d02ce178c20483e70afa15d406e80e70179178600480150006003c003801300220eac1dd8463002e00740108145007a010411c82670b9a050c126840d081e04ec20585e109ee13d4144827905ee07740e981c9037e06d416981a50586064c0c5818302f605cc0b681670bc610241f3857d01420424059811300fe021404880ed0ac2156c11f84310ab21044122857b04c616ea2f1c003001e00441d483bb002e0514020823904ce172c2e68143049a1034207813b081609c42b282a7055202040b28159016605ac151809b01420ad414e857d080e09b4197856b04e9178614580430ba217640f482fd03f60c141048313063617541498327072e0a5a2ecc003001e0ea40f081db03a2071c0de81b305a2068c2ec8437087209c413c82a7058205940c8816b031205c40c081788bb3000c00783a907560a242ee82f304e2076415381cf02ca07140b581bb02e206c40bc82cf030206840c481990321175610b831b06420a4c1c582948bbb0054001800f0022051402082670b9a050c126840d081e04ec205840907fa15f42e180a10166024a2edc009002a000c007801107560eec00b801d0042051401980410472099c2e585cd0282050c126840d081e04ec205850d0a161454280828904f215fc17b82bf0142037408481dd034202cc0738113059e01fc0408085017a032c07680ef0bb610241f385610ab615d412c8431047e) (ReplayFast.packedGroup 4 0x1766000800b0006003c003801300220eac2218017028a0104145823904ce17340a1824d081a103c09d840b0b9e0f0420985dd04fa0a2417b81dd03a607240df81b505a606942ec840907ce0ff42be85db04f204240918427078e0e8c089812b01da03bc08a85610bbe172c0bc81810312064416081a305a206cc16c81bd05be071c14081d105d6076c17782f5050e07ac1ad82ff03fa080c10485e3042e175410e85d3046217922e5c0010016000c0078007002600441d383a50882005c0a282390b9617340a1824d081a04ec20585cf07360e7c1e0826b04de09cc0a4814d053e05540ad8161055605c415982ad02c605740ab82a1053609b4197827507d615aa2efc01b047a177a2eac0010016010c2e783c10826177418d85d505260c9c1cb82968bb3000400580150006003c003801300220ea41d383a50882005c0a280410472099c2e585cd02860934206840f0276102c2e7839b073e0f04135826f04e605240a6829f02aa09c41528163055a1764059809b014215fc2be84cd0806101c13c82c30326062c0c1817b02e60ad41578165054e055c150829b04da0cbc13a83eb0ad51766000800b00120054001800f000e004c1dd84630b9e0e6c1cf83c108260204047856509be135c2d545cf8002002c001800f000e004c00883a9074e))) (q (ReplayFast.packedGroup 3 0x44c05081050afa10242b245dd8002002c00480150006003c003801300220ea41d383a5088e1124221844108c60514020828b04ce17340a1824d081a103c09d840b0b9e0e6c1cf83c1082609ac13782730bba09f40a4814d053e05542e88219042608342f081ff060207b42ec84e109b210dc21c8291051a16ac1388279062a023c152820b0166058c18380a1055a07f42be817105fe101c0bc81eb0302078c0c481dd0322074c16081c9034606fc16881b503660b4c0de82df034a071c14082c303a2064c0ed818b03c2060c0f4817b05fa05cc0fd82af060a059410482a70626055c10b82a1043a0a6c2f282250bcd) (q (ReplayFast.packedGroup 1 0x54001800f000e004c00883bb08c6051402082670b9a050c126840d081e04ec20585cf07360e7c1e084130bba13f427c84f709ea16ac04780fb0166) (ReplayFast.packedGroup 0 0x800b0012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x1000001002000000000200000200000092000000010400800181000240 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000001002000000000200000200000092000000010400800181000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x384450025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0xa0000000000000000000000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6040c481910332068416781b1037607140e785e10bc612ec247848d0bca177c1898209060a07ec0f981eb03c607740e981c9037e06d416981a50bce09e421c84c7051215c417a854b03b60bb411e83d305d215541428251090e176c2f445df842e0c6c2ef82928bd300dc12e81d105d2071c1718285037a0b7414182d705020d641b3834704fe0d5c2a0835f00ae14dc02c80488bcf001c009844308c209f42e582c10586068c0c982d103160b640c1827f02f60d1415a82748bcb002400a8043046a173c10f8323064e0a5426282968bc7000400580070026004423081450082003413385cb06520d042e68143049a103c22d813b081617441cd85af0b5a16d42c0847d090a152c2b845e18002002c00480150006003c1dd85d107360e7c286850b0ac9177e02185cf072e0e2c14b8295064e0c822eec007002600442218461002e051413e82390b9617340a1824d081a116c09d840b0ba2077417781d305d6072414281bf05be06d416c828105a60d5c0d282c303260aec0c5827703060d740bd82b50bb617742b18549085a09fc1a2856b04e91776000801d006e09742e5832b068217340a081430ba2109c11f828706b60dcc2a0805700d20164035804700b614a41f2853a8bb7005c01982390b9a050c20685d104b20d542b18427050d175e00380130892126c1488209061a0c4c147831b070a0a4a2ecc0010016001c009849b08be17340a081430ba20e7c1f685728b9f00040058009002a000c0078007002600441dd849b08be005c020823904ce17340a08143081a103c22d85d107360e7c27984f709ea13ac27785cf0142037408480b301ce044c0408083017a033407685650b8a10f41f3855b0aea0fbc1f685728b9f00040058003001e00441dd81450082003413385cb065217340a1824d081a103c22d813b081617441cd839f0afe15f42028409080e159404080b3012a02742a585708ba300040058009002a000c0078007002600441d483a70756111c2248443088211b424d846108be051401a8037008209cc13e828d0522097413385cd0282050c126840d081e116c09d840b04d2051c0a5814d0ba20eb41d783c9076a0fe421983a104e209e4144826f053e05541528163055a05c40bc81810312064416081a305a206cc0de81c703a2076c17a81eb03e607ec18282090626085c2e784f309d613bc2b8809d0176041c08c80b301ce044c095808301ba03cc09281290afe1714208825b0b4a10942ba83ed0ae5173e0048015000e004c008844908da126c0a280410522010c13382350b9a050c126840d081e116c09d840b0b9e15fc28085c3012602cc04e85710922174c1938297072a13141478295061a0c8c10c83148b9f001c0098011088e110c220846d08c2117c00b814504e609f414682390b9617340a1824d081e116c09d840b01ba042409180e7022604ac05d80ef022a15c424884770b9e0c1c0fe81f503da0bdc0ee81d3039206fc0da82d3034a0b0c0c9818b030605ec0b982b5055e0594153815705420a6c2ec832f04da101c2a745d98022005c0a282390b9a050c126840d08b604ec205856d04e9174600580150006003c003801300220ea41d283ab088e1124221844108da126c230845f028a00ec020827304fa0a3414882670b9a050c126840d081e116c09d840b04d60a640a7815102aa17441d883b307c20edc1fd843504e209e414482a502c60ab40b88179030206240c882c103460b440d981bd038e07440ed82f503d607cc0fd830504120c4c10b85d90bae098424885db0afe028406e81230166039c0958093017a04742e185750a0a129c2da45db800200540038013002211b424d8017028a003411c85cb065217340a1824d081a103c22d813b0816140420285c3012602cc04a8099013a156c2b884070a9517660008011002e0514020800d0472099c2e583290b9a050c126840d081e116c09d840b09d613bc2ba80bd01e6039c08980d701ba0404083855b0afe101c202854b0ae1175e0038013000a00442238449088611b424d8461002e051401c804104fa0a3414880430472099c2e68143049a1034207845b0276102c2e7830703fa07d40f682f703ba074c0e481bf05be06d414082d3034a0b0c0c9818b030605ec15a85d304460c9c11985d5062a0c34147839507020dc41b4836f052e150c280825f06d615fc13a81090ada044c07745d58012005400881450082010c1338235044217340a1824d081a103c22d813b0816086418e8323052a13141c582970526140425f857f0aea037407380bc8ba7001c009844909360a4410f832104320a5418a8389061a0a3a2e8c0010016002400a8003001e001c009801107520e9c1dd844708861104236846108be0514020800d04e609f414682670b960ca42e68143049a1034207845b0276102c1378547054201ec07481570166044c04a809b013a0284082857f0afa133420284030812101c13c82710aca152c15384f70ae205942488477055e173c18381fd03ea07b40f281df03aa072c0e081b705aa069c1628195031a06140be8175056e0ac40b382a902b20a8c14e826d065e15bc13a45cf800e004c224849b0522010c11a822104360c5c105830f062a0a3c10c838906460a522e6c13f0279172e001800f000e004c1d383a508861104230845f001a011411b839d0b8d) (ReplayFast.packedGroup 6 0x7440ed81e103d207c40fc8303040e0c4410a85d5051e0c3418281fb03e607ac0f181dd03a607240df81b50bce0b4c0d245e1801200540088017047217340a1840d081e116c2e8850b0bc210241f3855b0aea0fbc2ec45ef8002002c001800f000e004c1d483a7074a0eac2238443088211b4230845f04e609f414685d107360e7c135826f0292053414f81550bca175c13882a502c60ab40b88179030206240c8819903420b3c0d881bb038a073c0ec85e9060607e40f881e903c20bcc0ed828903a210e40e38279037a0b040d982d1034517a600380130892126c14882070bd20c422eec011002e007c0a282390b9a050c126840d08b604ec20582410ad9175e00a8003001e001c009846d0936173c1fe84370b85176e00a800f000e004c008846d093600bc2e68143081a103c22d85cf04aa10942ed8575081213242f085c309a613442cf45e38002002c00a8003001e001c009801107520e9c1d284470892110c220846d0936118422f8145005e00ec020800d04e609f4146829104ce172c19485cd02860934207845b0276102c2e8839b073e09ac1378149029a0a7c0aa85cf0bc6102420382710bc2152c15285e50ae2058c10c847d098e0ab418a82790b8605c426984d102f206040c481910582068c16881b3037a071c0e881db03c207a40f881f90606081c18882150bae128c12a84250b3e168423384b10bd209842da45d7800e004c00884470892110c236849b08c20514020827d051a0a4413385cd049a04ec20585d50bae177c2f483130b6a1234104848f060a07ec0f981eb03c607740e981c9037e06d42f382d30349175e000800700260044223844308da118401f800d04fa0a342e583410b9a050c22d8265097e17ac2c085ad09760a3c186830503f607cc0f581e303ba074c0e481bf036a175c16981a48bc700040058009002a000c0078007002600441d483a7074a0eac223844908861104236849b08c2117c01f800d04e609f414682910b960d042e6814308b617441cd839f04d609bc0a4814d053e05542f185db0bba142c21c83fd0bca0a241388219054a0c540b182ad02e205e40c08189032206640d082cf036206ec0e281cf03b20bcc0f481f103f20c0c1038311042a17a413284bf0bd616042d684b30bda06f40e381d10baa076c14782f5061a07ac18281fb03e517b600380130886118413e85cb03660b5c168827f03460d140cd827503260ad40c5818302f517ae02082670b9a050c20684b5095e16f22eec0010016000c007800700260ea41d383a5088e1124221844108da126c230845f007e0104139827d051a0a4413385cd0282050c20685d107360e7c135826f0292053414f815502b60584155816f02ee05fc0c3818f04f20afc0d082cf036206ec0e281cf0bba0f9c25082710bc20a942f2816304320ab418a817102f206040c481910582068c16881b3037a071c0e881db03c207a40f881f90606081c18882150bd209942ea828f061a0c140fd81f303d6078c0ee81d3039206fc0da82d3034a175c25a84af0b79175e000800700260044230800d0b960d042e6814308b616042f384b30b591756000800700260014223844908da126c14682910086172c19483410b9e0e541c48381052e0a54193831f06420c9410b82290626082418281fb03e607ac0f181dd03a60bac0e4828505be0a041ab836f0a6917a600380130892126c14880430b9e177c189830b051e0e541c48385052e0a54149832706420c622eec00b0006003c003801300220eac223844908da126c00b8025005600cc01b828d0522010c11c825d046a17340a08143081a103c22d85d10b9e15842ad825907de109c1e3841b074617642ba84bf094e129424f85a30492162412885dd086e0a242f482f503d607cc0fd830504120c4c10b85d3064e175418a85d7061a0c8c1478389052917a6000803704ba172c195834103b60bb40e882e9050e071c142835b05ba0a041ab853b0a82016c03580688bbb00040058003001e001c00983a9074e0e942238443088211b4230845f04e609f414685d107360e7c135826f0292053414f815504e2178415285e50bbe058c10882ad0bae05c4182817903f606040f9818903d606440f182c103ba068c0e982d1039206cc0df81bd036a071c16981d10bba069419a82c3057609da2edc015001e004400b82390b9a050c206840f08b6174425184250aea156c26483ef0bb1178e000800b002a003c00380130022126c22f8017006600ec11c85cd0282050c206840f08b617441cf82610bc615842ad825907de109c2ed84a30aea13241f685728bb7000400580150006003c0038013002211b424d8145006e0104006825d04ce172c19485cd02860934206840f08b604ec20585d10736173c2ed85d90aea12fc25385a30b5e16d4242850508fa170c2b884370a95176e000800b002a000c00780130022051401b8041001a097413385cb065217340a1824d081a103c22d813b081617441cd83fd0992131c2ba8571097e129c2a585a3090a16ba2f1c00100160054001800f000e004c00883a9074e0e941d584470892110c220846d0936118422f801700360514015800d04e609f414682910472172c19485cd0282050c126840f08b604ec20585d107360e7c135826f0292053414f815507ce10942508271054a058c156817102f2)) (q (ReplayFast.packedGroup 5 0x4c00883a9074e0e94223844908861104236849b08c2117c00b814500760104139827d051a0a4411c82670b9617340a1824d081a103c22d813b081617441cd839f04d609bc0a4814d053e05542f1857f0afa140423f84cd0812101c2f2827904e20a940b182ad02e205e40c0818903220b040d182d1036606f40e381d103b607840f481f103f20c0c2e785df0bd20c4c130849104120c140fd81f303d6078c0ee81d3039206fc0da82d905a6069416181930316060c0bd8173056a0abc0b282a702ae0a8414d826d065e0d0c13a827f08ca15b42da80ef0226043a2e7c00700260044223844908da126c0a2803b007e010414682910086099c2e68143049a1034207813b0816173c2f1857f0a02179410c831504ca12fc2f581bf0392074c0ee81e303d607cc0fd830504120c3418985d9042e17541ca8261052e0c9c2e945d5800e004c00884630936051401e804104ce17340a1824d081a103c09d840b0bc615fc280847f08220a3c24884bb0b8216f42da8263098202b42dc80b301211766000800b002a000c0078007002600441d483a7074a111c2248443088211b424d846108be0514020800d04e609f4146829104ce172c19485cd02860934206840f08b604ec20585d107360e7c135826f0292053414f81550bc615fc2be8501099a10442028409080e09e413882a502c60ab40b88179030206240c882c103460b440d981bd038e07440ed81e103d207c40fc8303040e0c4410a80af01ca02cc0738083016e02ec05e85d90a9615d42b884250922175414745eb8002002c00a8003001e001c009801107520e9c1d284430882118422f8017028a0104139827d0472099c2e585cd02860934206840f08b604ec20585d107360e7c135826f0292053414f81550bc615fc2be84cd0812101c13c8271054a058c156817102f206040c481910582068c16881b505b20b4c0d282c30326062c0c1817b02e60ad41578165054e055c150829b04da0cbc1a1827504fe12cc2b685eb022e04ac09345e38002002c00a8003001e001c009801107520e9c1d284470892110c220846308da126c230845f0042051401e803f008209cc13e828d0522099c2e68143049a103409d85d107360e7c135826f0292053414f815502b60584155816f02ee05fc0c3818f0142037408481230166039c089812b00fa020404180850122024c05b80bb017a02fc06180c901da03bc07b80f901fe045408e85e30952124423b84750bb617742f085e50bae17bc10c827104ca17ac2e085bd062a0a9413184c102c616e41568411048a0fbc1f881710aee05e4264818104f2062415f819103420b3c2f681bd038e) (ReplayFast.packedGroup 0 0x100160054001800f000e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x2000001002000000000200000200000092000000010400800181000240 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000001002000000000200000200000092000000010400800181000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x384450025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0xa0000000000000000000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x23048d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2000000000000000000000000000000020000000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  by_cases h_96 : (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1)
  ·
    have b96 : plus l z d 96 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 31 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_96)
    by_cases h_32 : (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1)
    ·
      have b32 : plus l z d 32 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 31 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_32)
      exact peel_all [65,193] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b32,b96]) rfl
    ·
      have b32 : plus l z d 32 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 31 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_32) (eq.mp a))
      by_cases h_114 : (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1)
      ·
        have b114 : plus l z d 114 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 114 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 49 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_114)
        by_cases h_50 : (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1)
        ·
          have b50 : plus l z d 50 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_50)
          exact peel_all [101,103] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b50,b51]) rfl
        ·
          have b50 : plus l z d 50 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_50) (eq.mp a))
          exact peel_all [6,9,24,31,32,47,58,64,97,100,103,129,153,193,204,229] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b16,b23,b29,b32,b48,b50,b51,b64,b76,b96,b102,b114]) rfl
      ·
        have b114 : plus l z d 114 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 114 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 49 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_114) (eq.mp a))
        by_cases h_50 : (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1)
        ·
          have b50 : plus l z d 50 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_50)
          exact peel_all [101,103] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b50,b51]) rfl
        ·
          have b50 : plus l z d 50 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_50) (eq.mp a))
          exact peel_all [6,9,24,31,32,47,58,64,97,100,103,129,153,193,204,228] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b16,b23,b29,b32,b48,b50,b51,b64,b76,b96,b102,b114]) rfl
  ·
    have b96 : plus l z d 96 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 31 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_96) (eq.mp a))
    by_cases h_32 : (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1)
    ·
      have b32 : plus l z d 32 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 31 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_32)
      by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
      ·
        have b70 : plus l z d 70 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_70)
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [13,141] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b6,b70]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [6,9,12,24,31,32,47,58,65,97,103,129,141,153,192,204] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b6,b12,b15,b16,b23,b29,b32,b48,b51,b64,b70,b76,b96,b102]) rfl
      ·
        have b70 : plus l z d 70 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [6,9,13,31,103] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b6,b15,b51]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [6,9,12,24,31,32,47,58,65,97,103,129,140,153,192,204] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b6,b12,b15,b16,b23,b29,b32,b48,b51,b64,b70,b76,b96,b102]) rfl
    ·
      have b32 : plus l z d 32 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 31 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_32) (eq.mp a))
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
          exact peel_all [125,253] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          exact peel_all [6,9,24,31,32,47,58,64,97,103,124,129,153,192,204,253] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b16,b23,b29,b32,b48,b51,b62,b64,b76,b96,b102,b126]) rfl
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
          exact peel_all [6,9,24,31,58,64,97,103,125,129,153,192,204,252] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b29,b32,b48,b51,b62,b64,b76,b96,b102,b126]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          exact peel_all [6,9,24,31,32,47,58,64,97,103,124,129,153,192,204,252] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b16,b23,b29,b32,b48,b51,b62,b64,b76,b96,b102,b126]) rfl
