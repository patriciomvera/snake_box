import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 139105067032699)) (leaf 48051224604)) (.fork (leaf 54155709) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4456849) (leaf 1208304440598833875863278518376)) (leaf 464315605771)) (.fork (leaf 56498907) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 990405230067978467210733617168)) (leaf 442166977231)) (.fork (leaf 55384659) (leaf 106115691372703))) (.fork (.fork (leaf 4522453) (leaf 7147429601283)) (.fork (leaf 58006419) (leaf 136904835899561))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 141304224751809)) (leaf 53689057392)) (.fork (leaf 54729219) (leaf 95119231787051))) (.fork (.fork (leaf 4489627) (leaf 470893077275)) (.fork (leaf 57105189) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 1109271653573446052925511303232)) (leaf 452503003883)) (.fork (leaf 55941783) (leaf 121509793800269))) (.fork (.fork (leaf 53188935) (leaf 62127843434573)) (.fork (leaf 39729766433) (leaf 138004481400955))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 140204578660475)) (leaf 51004375112)) (.fork (leaf 54499815) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4473219) (leaf 1267728283084220674327277469824)) (leaf 466329117457)) (.fork (leaf 56859399) (leaf 129207986053219)))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 1049828770395719859609753681960)) (leaf 445120127705)) (.fork (leaf 55614063) (leaf 114912723574861))) (.fork (.fork (leaf 4563499) (leaf 47830836387863)) (.fork (leaf 58384695) (leaf 137997233119323))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 767577834835439091427274276886)) (leaf 437334549187)) (.fork (leaf 55056939) (leaf 105014032031887))) (.fork (.fork (leaf 4506001) (leaf 475188568873)) (.fork (leaf 57613155) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 1138976170883411369896697168012)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 124802288115811))) (.fork (.fork (leaf 53762445) (leaf 67626072629275)) (.fork (leaf 43488321625) (leaf 138005152948451))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 140200686117047)) (leaf 49259331630)) (.fork (leaf 54335955) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4456905) (leaf 1247920940039696207939779362936)) (leaf 464852542219)) (.fork (leaf 56679153) (leaf 127008827564131)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1005271995260933923337441165334)) (leaf 443643552467)) (.fork (leaf 55450203) (leaf 109411004637315))) (.fork (.fork (leaf 4538825) (leaf 31339772813337)) (.fork (leaf 58203051) (leaf 136905775554777))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 141304358969537)) (leaf 54628696190)) (.fork (leaf 54893079) (leaf 101716973625397))) (.fork (.fork (leaf 4489677) (leaf 473577759523)) (.fork (leaf 57285435) (leaf 133605897822307)))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 1129066605497276867736515969096)) (leaf 455321920243)) (.fork (leaf 56007327) (leaf 123709085556881))) (.fork (.fork (leaf 53565813) (leaf 65427854876711)) (.fork (leaf 41877512257) (leaf 138005018271867))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 141302345244833)) (leaf 52212482138)) (.fork (leaf 54663675) (leaf 87421577486363))) (.fork (.fork (leaf 4473315) (leaf 467805692693)) (.fork (leaf 56924943) (leaf 130305886871629)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 1079557465668652625655670014100)) (leaf 448207512287)) (.fork (leaf 55777923) (leaf 118211393167559))) (.fork (.fork (leaf 5021876) (leaf 53328528777241)) (.fork (leaf 58399683) (leaf 138001394393243))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 841863304062557166928214392852)) (leaf 440556167885)) (.fork (leaf 55220799) (leaf 106114751766673))) (.fork (.fork (leaf 4522389) (leaf 476799378221)) (.fork (leaf 57809787) (leaf 136903762026697)))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 1163737994057486516208356474966)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 124806583574659))) (.fork (.fork (leaf 53959077) (leaf 68725718556749)) (.fork (leaf 46574649350) (leaf 139104664461493))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 139105067229307)) (leaf 48453926946)) (.fork (leaf 54303183) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456873) (leaf 1223161534459014884902751813742)) (leaf 464584073995)) (.fork (leaf 56531679) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 990414902064898750246514917392)) (leaf 443375084243)) (.fork (leaf 55417431) (leaf 107212249784323))) (.fork (.fork (leaf 4522497) (leaf 13745036271621)) (.fork (leaf 58039191) (leaf 136905372803301))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 141304358772929)) (leaf 54225993848)) (.fork (leaf 54860307) (leaf 98416693764227))) (.fork (.fork (leaf 4489643) (leaf 472235418401)) (.fork (leaf 57252663) (leaf 132506789388457)))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 1109271653573455062324326170688)) (leaf 452771472107)) (.fork (leaf 55974555) (leaf 122608365592731))) (.fork (.fork (leaf 53385567) (leaf 62129722466349)) (.fork (leaf 41206341687) (leaf 138004481728683))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 140204578857083)) (leaf 51809779796)) (.fork (leaf 54532587) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4473269) (leaf 2631743855013002399413158475791326184317681676)) (leaf 467537224469)) (.fork (leaf 56892171) (leaf 130303739076653)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 1054795642494563965795006758954)) (leaf 445388595929)) (.fork (leaf 55646835) (leaf 116008879808643))) (.fork (.fork (leaf 5014110) (leaf 48930482233353)) (.fork (leaf 58384725) (leaf 138001260044443))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (leavePort h 21 (sub (by decide)) [21, 24, 18, 30, 6, 54, 85, 88, 82, 94, 70, 118] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(incC true 9 19 7 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 836910939368709853920291733522)) (leaf 437603017411)) (.fork (leaf 55089711) (leaf 105014166282395))) (.fork (.fork (leaf 4506027) (leaf 475457037097)) (.fork (leaf 57645927) (leaf 134705544077493)))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 1153833264669805403740172337234)) (leaf 457066963705)) (.fork (leaf 56302275) (leaf 124805778268291))) (.fork (.fork (leaf 53926305) (leaf 68723570810925)) (.fork (leaf 44562194537) (leaf 139103322218701))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 13 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 140204577906811)) (leaf 50064736314)) (.fork (leaf 54368727) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4456961) (leaf 1252872095844639916863203786938)) (leaf 466060649233)) (.fork (leaf 56711925) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 1030033818471898054197563752480)) (leaf 443912020691)) (.fork (leaf 55581291) (leaf 112711552868493))) (.fork (.fork (leaf 4555177) (leaf 37933755179011)) (.fork (leaf 58383297) (leaf 137997098901595))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 8 16 7 (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 703197093815532109814848192524)) (leaf 435857973953)) (.fork (leaf 55024167) (leaf 102814740275227))) (.fork (.fork (leaf 4489729) (leaf 473846227747)) (.fork (leaf 57449295) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4424193) (leaf 1129071441495703231432567619656)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 123709622493385))) (.fork (.fork (leaf 53598585) (leaf 67623924949019)) (.fork (leaf 43085619283) (leaf 138005018599603))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 141303956185305)) (leaf 52883652708)) (.fork (leaf 54696447) (leaf 89620063739907))) (.fork (.fork (leaf 4473321) (leaf 470624609051)) (.fork (leaf 57072417) (leaf 130306960629837)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 1104319288879598739917588643902)) (leaf 451160662759)) (.fork (leaf 55810695) (leaf 120407194820635))) (.fork (.fork (leaf 52822711) (leaf 53332555767885)) (.fork (leaf 38521659407) (leaf 138003407790235))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 955748349207967563039883952259)) (leaf 441898509007)) (.fork (leaf 55253571) (leaf 106115288703145))) (.fork (.fork (leaf 4522421) (leaf 478275953455)) (.fork (leaf 57842559) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 1193447346517305449837751713954)) (leaf 461630923525)) (.fork (leaf 56367819) (leaf 124807926014083))) (.fork (.fork (leaf 54122937) (leaf 70927023743073)) (.fork (leaf 47245819920) (leaf 139105066262651))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 139105067163771)) (leaf 48185458718)) (.fork (leaf 54172095) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456871) (leaf 1208304440598833875863278780520)) (leaf 464449839883)) (.fork (leaf 56515293) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 990414902064831194602836918288)) (leaf 442301211343)) (.fork (leaf 55401045) (leaf 107211444477955))) (.fork (.fork (leaf 4522489) (leaf 11545476112387)) (.fork (leaf 58022805) (leaf 136904835899593))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 141304224768221)) (leaf 53823291506)) (.fork (leaf 54843921) (leaf 97318390046765))) (.fork (.fork (leaf 4489633) (leaf 472101184289)) (.fork (leaf 57236277) (leaf 132506789159081)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 1109271653573455062323789299776)) (leaf 452637237995)) (.fork (leaf 55958169) (leaf 121510062301261))) (.fork (.fork (leaf 53205321) (leaf 62128917192781)) (.fork (leaf 40132468775) (leaf 138004481663099))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 140204578791547)) (leaf 51407077454)) (.fork (leaf 54516201) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4473257) (leaf 2431034422976244434814670925645829369170640906)) (leaf 467402990357)) (.fork (leaf 56875785) (leaf 130303738617901)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 1049843277800734667185862017064)) (leaf 445254361817)) (.fork (leaf 55630449) (leaf 114912724066449))) (.fork (.fork (leaf 4972718) (leaf 47832447000599)) (.fork (leaf 58384717) (leaf 137997233135739))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 822024830477183337389646970892)) (leaf 437468783299)) (.fork (leaf 55073325) (leaf 105014032031895))) (.fork (.fork (leaf 4506025) (leaf 475322802985)) (.fork (leaf 57629541) (leaf 134702591025205)))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 1143928535577249675705230409806)) (leaf 456932729593)) (.fork (leaf 56187573) (leaf 124805644050563))) (.fork (.fork (leaf 53778831) (leaf 67626206978075)) (.fork (leaf 43756789853) (leaf 138005287166179))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 140202833862815)) (leaf 49796268086)) (.fork (leaf 54352341) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4456953) (leaf 1247920940039705221736103870584)) (leaf 465926415121)) (.fork (leaf 56695539) (leaf 128108474212521)))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 1015176725534081272640691126410)) (leaf 443777786579)) (.fork (leaf 55466589) (leaf 109412615250051))) (.fork (.fork (leaf 4538849) (leaf 33538661785629)) (.fork (leaf 58219437) (leaf 137997098901563))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 15 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 698225385127853240133640929290)) (leaf 434381398715)) (.fork (leaf 54909465) (leaf 102814739554331))) (.fork (.fork (leaf 4489725) (leaf 473711993635)) (.fork (leaf 57432909) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 1129071441200555326253214793800)) (leaf 455456154355)) (.fork (leaf 56122029) (leaf 123709085556937))) (.fork (.fork (leaf 53582199) (leaf 67623924883483)) (.fork (leaf 42686259806) (leaf 138005018534011))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 141303956119745)) (leaf 52615184480)) (.fork (leaf 54680061) (leaf 89619258433539))) (.fork (.fork (leaf 4473317) (leaf 470490374939)) (.fork (leaf 57056031) (leaf 130306155323469)))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 1084509830141125496230477217846)) (leaf 451026428647)) (.fork (leaf 55794309) (leaf 120406926319643))) (.fork (.fork (leaf 5218508) (leaf 53332555702301)) (.fork (leaf 38118957065) (leaf 138001528610971))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 911196409186092210184164016208)) (leaf 440690401997)) (.fork (leaf 55237185) (leaf 106114751766697))) (.fork (.fork (leaf 4522395) (leaf 476933612333)) (.fork (leaf 57826173) (leaf 136904298930377)))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 1188499817268455151218130681952)) (leaf 460288582399)) (.fork (leaf 56351433) (leaf 124807791796355))) (.fork (.fork (leaf 53975463) (leaf 69826572574823)) (.fork (leaf 46843117578) (leaf 139104933028021))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 140200686117023)) (leaf 48856629288)) (.fork (leaf 54319569) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4456897) (leaf 1247918824308831417896466317432)) (leaf 464718308107)) (.fork (leaf 56548065) (leaf 125909316690019)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 1000319630567095617528907464724)) (leaf 443509318355)) (.fork (leaf 55433817) (leaf 107213323526147))) (.fork (.fork (leaf 4530727) (leaf 29140078338053)) (.fork (leaf 58186665) (leaf 136905641205941))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 141304358904001)) (leaf 54494462076)) (.fork (leaf 54876693) (leaf 99517413531813))) (.fork (.fork (leaf 4489665) (leaf 472369652513)) (.fork (leaf 57269049) (leaf 132507057627309)))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 1109271653573455062324326301760)) (leaf 452905706219)) (.fork (leaf 55990941) (leaf 123708011454609))) (.fork (.fork (leaf 53401953) (leaf 62129856897071)) (.fork (leaf 41743278143) (leaf 138004616012003))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 14 28 8 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 140204713140347)) (leaf 51944013910)) (.fork (leaf 54548973) (leaf 87421576536091))) (.fork (.fork (leaf 4473289) (leaf 467671458581)) (.fork (leaf 56908557) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 1059748007188411278803332268172)) (leaf 448073278175)) (.fork (leaf 55761537) (leaf 118210990497927))) (.fork (.fork (leaf 5021748) (leaf 48934106603545)) (.fork (leaf 58384753) (leaf 138001260109979))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 841863304062557165278745624596)) (leaf 440421933773)) (.fork (leaf 55204413) (leaf 106113677910161))) (.fork (.fork (leaf 4506085) (leaf 476665144109)) (.fork (leaf 57662313) (leaf 136902151184565)))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 1158785629363652716749034913876)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 124806046703747))) (.fork (.fork (leaf 53942691) (leaf 68725718491165)) (.fork (leaf 46173003905) (leaf 139104127393965))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 140204578398331)) (leaf 50601672770)) (.fork (leaf 54483429) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4465183) (leaf 1257824460501553204927940493436)) (leaf 466194883345)) (.fork (leaf 56728311) (leaf 129207851573347)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1044890913106887354177939357734)) (leaf 444985893593)) (.fork (leaf 55597677) (leaf 112713163448397))) (.fork (.fork (leaf 4555201) (leaf 40133852209157)) (.fork (leaf 58384669) (leaf 137997233119291))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 767577832769376733023948816406)) (leaf 435992208065)) (.fork (leaf 55040553) (leaf 102815008776219))) (.fork (.fork (leaf 4497955) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 133606435217507)))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 1129071441495734758279226654792)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 124801751244899))) (.fork (.fork (leaf 53746059) (leaf 67624059232283)) (.fork (leaf 43219853397) (leaf 138005018599635))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 141303956283609)) (leaf 53286355050)) (.fork (leaf 54712833) (leaf 91818818592899))) (.fork (.fork (leaf 4489617) (leaf 470758843163)) (.fork (leaf 57088803) (leaf 130307497500845)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1109252612881106658073752371264)) (leaf 452368769771)) (.fork (leaf 55827081) (leaf 120409073868827))) (.fork (.fork (leaf 53002939) (leaf 62125695688749)) (.fork (leaf 39192829977) (leaf 138003542139035))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 985462537371051437238592258062)) (leaf 442032743119)) (.fork (leaf 55269957) (leaf 106115557138605))) (.fork (.fork (leaf 4522433) (leaf 478410187567)) (.fork (leaf 57990033) (leaf 136904835670185)))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 1198399711211152762293703704676)) (leaf 463107498759)) (.fork (leaf 56482521) (leaf 124808194449539))) (.fork (.fork (leaf 54139323) (leaf 72018749857795)) (.fork (leaf 47380054034) (leaf 139105066770555))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 139105067032699)) (leaf 48051224604)) (.fork (leaf 54155709) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4456849) (leaf 1208304440598833875863278518376)) (leaf 464315605771)) (.fork (leaf 56498907) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 990405230067978467210733617168)) (leaf 442166977231)) (.fork (leaf 55384659) (leaf 106115691372703))) (.fork (.fork (leaf 4522453) (leaf 7147429601283)) (.fork (leaf 58006419) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 141304224751809)) (leaf 53689057392)) (.fork (leaf 54729219) (leaf 95119231787051))) (.fork (.fork (leaf 4489627) (leaf 470893077275)) (.fork (leaf 57105189) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 1109271653573446052925511303232)) (leaf 452503003883)) (.fork (leaf 55941783) (leaf 121509793800269))) (.fork (.fork (leaf 53188935) (leaf 62127843434573)) (.fork (leaf 39729766433) (leaf 138004481400955)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 140204578660475)) (leaf 51004375112)) (.fork (leaf 54499815) (leaf 85218258542619))) (.fork (.fork (.fork (leaf 4473219) (leaf 1267728283084220674327277469824)) (leaf 466329117457)) (.fork (leaf 56859399) (leaf 129207986053219)))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 1049828770395719859609753681960)) (leaf 445120127705)) (.fork (leaf 55614063) (leaf 114912723574861))) (.fork (.fork (leaf 4563499) (leaf 47830836387863)) (.fork (leaf 58384695) (leaf 137997233119323))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 767577834835439091427274276886)) (leaf 437334549187)) (.fork (leaf 55056939) (leaf 105014032031887))) (.fork (.fork (leaf 4506001) (leaf 475188568873)) (.fork (leaf 57613155) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 1138976170883411369896697168012)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 124802288115811))) (.fork (.fork (leaf 53762445) (leaf 67626072629275)) (.fork (leaf 43488321625) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 140200686117047)) (leaf 49259331630)) (.fork (leaf 54335955) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4456905) (leaf 1247920940039696207939779362936)) (leaf 464852542219)) (.fork (leaf 56679153) (leaf 127008827564131)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1005271995260933923337441165334)) (leaf 443643552467)) (.fork (leaf 55450203) (leaf 109411004637315))) (.fork (.fork (leaf 4538825) (leaf 31339772813337)) (.fork (leaf 58203051) (leaf 136905775554777))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 141304358969537)) (leaf 54628696190)) (.fork (leaf 54893079) (leaf 101716973625397))) (.fork (.fork (leaf 4489677) (leaf 473577759523)) (.fork (leaf 57285435) (leaf 133605897822307)))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 1129066605497276867736515969096)) (leaf 455321920243)) (.fork (leaf 56007327) (leaf 123709085556881))) (.fork (.fork (leaf 53565813) (leaf 65427854876711)) (.fork (leaf 41877512257) (leaf 138005018271867)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 141302345244833)) (leaf 52212482138)) (.fork (leaf 54663675) (leaf 87421577486363))) (.fork (.fork (leaf 4473315) (leaf 467805692693)) (.fork (leaf 56924943) (leaf 130305886871629)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 1079557465668652625655670014100)) (leaf 448207512287)) (.fork (leaf 55777923) (leaf 118211393167559))) (.fork (.fork (leaf 5021876) (leaf 53328528777241)) (.fork (leaf 58399683) (leaf 138001394393243))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 841863304062557166928214392852)) (leaf 440556167885)) (.fork (leaf 55220799) (leaf 106114751766673))) (.fork (.fork (leaf 4522389) (leaf 476799378221)) (.fork (leaf 57809787) (leaf 136903762026697)))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 1163737994057486516208356474966)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 124806583574659))) (.fork (.fork (leaf 53959077) (leaf 68725718556749)) (.fork (leaf 46574649350) (leaf 139104664461493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 139105067229307)) (leaf 48453926946)) (.fork (leaf 54303183) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456873) (leaf 1223161534459014884902751813742)) (leaf 464584073995)) (.fork (leaf 56531679) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 990414902064898750246514917392)) (leaf 443375084243)) (.fork (leaf 55417431) (leaf 107212249784323))) (.fork (.fork (leaf 4522497) (leaf 13745036271621)) (.fork (leaf 58039191) (leaf 136905372803301))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 141304358772929)) (leaf 54225993848)) (.fork (leaf 54860307) (leaf 98416693764227))) (.fork (.fork (leaf 4489643) (leaf 472235418401)) (.fork (leaf 57252663) (leaf 132506789388457)))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 1109271653573455062324326170688)) (leaf 452771472107)) (.fork (leaf 55974555) (leaf 122608365592731))) (.fork (.fork (leaf 53385567) (leaf 62129722466349)) (.fork (leaf 41206341687) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 140204578857083)) (leaf 51809779796)) (.fork (leaf 54532587) (leaf 87420906365063))) (.fork (.fork (.fork (leaf 4473269) (leaf 2631743855013002399413158475791326184317681676)) (leaf 467537224469)) (.fork (leaf 56892171) (leaf 130303739076653)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 1054795642494563965795006758954)) (leaf 445388595929)) (.fork (leaf 55646835) (leaf 116008879808643))) (.fork (.fork (leaf 5014110) (leaf 48930482233353)) (.fork (leaf 58384725) (leaf 138001260044443))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 836910939368709853920291733522)) (leaf 437603017411)) (.fork (leaf 55089711) (leaf 105014166282395))) (.fork (.fork (leaf 4506027) (leaf 475457037097)) (.fork (leaf 57645927) (leaf 134705544077493)))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 1153833264669805403740172337234)) (leaf 457066963705)) (.fork (leaf 56302275) (leaf 124805778268291))) (.fork (.fork (leaf 53926305) (leaf 68723570810925)) (.fork (leaf 44562194537) (leaf 139103322218701))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 140204577906811)) (leaf 50064736314)) (.fork (leaf 54368727) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4456961) (leaf 1252872095844639916863203786938)) (leaf 466060649233)) (.fork (leaf 56711925) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 1030033818471898054197563752480)) (leaf 443912020691)) (.fork (leaf 55581291) (leaf 112711552868493))) (.fork (.fork (leaf 4555177) (leaf 37933755179011)) (.fork (leaf 58383297) (leaf 137997098901595))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 703197093815532109814848192524)) (leaf 435857973953)) (.fork (leaf 55024167) (leaf 102814740275227))) (.fork (.fork (leaf 4489729) (leaf 473846227747)) (.fork (leaf 57449295) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4424193) (leaf 1129071441495703231432567619656)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 123709622493385))) (.fork (.fork (leaf 53598585) (leaf 67623924949019)) (.fork (leaf 43085619283) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 141303956185305)) (leaf 52883652708)) (.fork (leaf 54696447) (leaf 89620063739907))) (.fork (.fork (leaf 4473321) (leaf 470624609051)) (.fork (leaf 57072417) (leaf 130306960629837)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 1104319288879598739917588643902)) (leaf 451160662759)) (.fork (leaf 55810695) (leaf 120407194820635))) (.fork (.fork (leaf 52822711) (leaf 53332555767885)) (.fork (leaf 38521659407) (leaf 138003407790235))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 955748349207967563039883952259)) (leaf 441898509007)) (.fork (leaf 55253571) (leaf 106115288703145))) (.fork (.fork (leaf 4522421) (leaf 478275953455)) (.fork (leaf 57842559) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 1193447346517305449837751713954)) (leaf 461630923525)) (.fork (leaf 56367819) (leaf 124807926014083))) (.fork (.fork (leaf 54122937) (leaf 70927023743073)) (.fork (leaf 47245819920) (leaf 139105066262651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 139105067163771)) (leaf 48185458718)) (.fork (leaf 54172095) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456871) (leaf 1208304440598833875863278780520)) (leaf 464449839883)) (.fork (leaf 56515293) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 990414902064831194602836918288)) (leaf 442301211343)) (.fork (leaf 55401045) (leaf 107211444477955))) (.fork (.fork (leaf 4522489) (leaf 11545476112387)) (.fork (leaf 58022805) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 141304224768221)) (leaf 53823291506)) (.fork (leaf 54843921) (leaf 97318390046765))) (.fork (.fork (leaf 4489633) (leaf 472101184289)) (.fork (leaf 57236277) (leaf 132506789159081)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 1109271653573455062323789299776)) (leaf 452637237995)) (.fork (leaf 55958169) (leaf 121510062301261))) (.fork (.fork (leaf 53205321) (leaf 62128917192781)) (.fork (leaf 40132468775) (leaf 138004481663099)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 140204578791547)) (leaf 51407077454)) (.fork (leaf 54516201) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4473257) (leaf 2431034422976244434814670925645829369170640906)) (leaf 467402990357)) (.fork (leaf 56875785) (leaf 130303738617901)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 1049843277800734667185862017064)) (leaf 445254361817)) (.fork (leaf 55630449) (leaf 114912724066449))) (.fork (.fork (leaf 4972718) (leaf 47832447000599)) (.fork (leaf 58384717) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 822024830477183337389646970892)) (leaf 437468783299)) (.fork (leaf 55073325) (leaf 105014032031895))) (.fork (.fork (leaf 4506025) (leaf 475322802985)) (.fork (leaf 57629541) (leaf 134702591025205)))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 1143928535577249675705230409806)) (leaf 456932729593)) (.fork (leaf 56187573) (leaf 124805644050563))) (.fork (.fork (leaf 53778831) (leaf 67626206978075)) (.fork (leaf 43756789853) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 140202833862815)) (leaf 49796268086)) (.fork (leaf 54352341) (leaf 85216110829595))) (.fork (.fork (.fork (leaf 4456953) (leaf 1247920940039705221736103870584)) (leaf 465926415121)) (.fork (leaf 56695539) (leaf 128108474212521)))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 1015176725534081272640691126410)) (leaf 443777786579)) (.fork (leaf 55466589) (leaf 109412615250051))) (.fork (.fork (leaf 4538849) (leaf 33538661785629)) (.fork (leaf 58219437) (leaf 137997098901563))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 698225385127853240133640929290)) (leaf 434381398715)) (.fork (leaf 54909465) (leaf 102814739554331))) (.fork (.fork (leaf 4489725) (leaf 473711993635)) (.fork (leaf 57432909) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 1129071441200555326253214793800)) (leaf 455456154355)) (.fork (leaf 56122029) (leaf 123709085556937))) (.fork (.fork (leaf 53582199) (leaf 67623924883483)) (.fork (leaf 42686259806) (leaf 138005018534011)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 141303956119745)) (leaf 52615184480)) (.fork (leaf 54680061) (leaf 89619258433539))) (.fork (.fork (leaf 4473317) (leaf 470490374939)) (.fork (leaf 57056031) (leaf 130306155323469)))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 1084509830141125496230477217846)) (leaf 451026428647)) (.fork (leaf 55794309) (leaf 120406926319643))) (.fork (.fork (leaf 5218508) (leaf 53332555702301)) (.fork (leaf 38118957065) (leaf 138001528610971))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 911196409186092210184164016208)) (leaf 440690401997)) (.fork (leaf 55237185) (leaf 106114751766697))) (.fork (.fork (leaf 4522395) (leaf 476933612333)) (.fork (leaf 57826173) (leaf 136904298930377)))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 1188499817268455151218130681952)) (leaf 460288582399)) (.fork (leaf 56351433) (leaf 124807791796355))) (.fork (.fork (leaf 53975463) (leaf 69826572574823)) (.fork (leaf 46843117578) (leaf 139104933028021)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 140200686117023)) (leaf 48856629288)) (.fork (leaf 54319569) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4456897) (leaf 1247918824308831417896466317432)) (leaf 464718308107)) (.fork (leaf 56548065) (leaf 125909316690019)))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 1000319630567095617528907464724)) (leaf 443509318355)) (.fork (leaf 55433817) (leaf 107213323526147))) (.fork (.fork (leaf 4530727) (leaf 29140078338053)) (.fork (leaf 58186665) (leaf 136905641205941))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 141304358904001)) (leaf 54494462076)) (.fork (leaf 54876693) (leaf 99517413531813))) (.fork (.fork (leaf 4489665) (leaf 472369652513)) (.fork (leaf 57269049) (leaf 132507057627309)))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 1109271653573455062324326301760)) (leaf 452905706219)) (.fork (leaf 55990941) (leaf 123708011454609))) (.fork (.fork (leaf 53401953) (leaf 62129856897071)) (.fork (leaf 41743278143) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 140204713140347)) (leaf 51944013910)) (.fork (leaf 54548973) (leaf 87421576536091))) (.fork (.fork (leaf 4473289) (leaf 467671458581)) (.fork (leaf 56908557) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 1059748007188411278803332268172)) (leaf 448073278175)) (.fork (leaf 55761537) (leaf 118210990497927))) (.fork (.fork (leaf 5021748) (leaf 48934106603545)) (.fork (leaf 58384753) (leaf 138001260109979))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 841863304062557165278745624596)) (leaf 440421933773)) (.fork (leaf 55204413) (leaf 106113677910161))) (.fork (.fork (leaf 4506085) (leaf 476665144109)) (.fork (leaf 57662313) (leaf 136902151184565)))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 1158785629363652716749034913876)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 124806046703747))) (.fork (.fork (leaf 53942691) (leaf 68725718491165)) (.fork (leaf 46173003905) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 140204578398331)) (leaf 50601672770)) (.fork (leaf 54483429) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4465183) (leaf 1257824460501553204927940493436)) (leaf 466194883345)) (.fork (leaf 56728311) (leaf 129207851573347)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1044890913106887354177939357734)) (leaf 444985893593)) (.fork (leaf 55597677) (leaf 112713163448397))) (.fork (.fork (leaf 4555201) (leaf 40133852209157)) (.fork (leaf 58384669) (leaf 137997233119291))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 767577832769376733023948816406)) (leaf 435992208065)) (.fork (leaf 55040553) (leaf 102815008776219))) (.fork (.fork (leaf 4497955) (leaf 473980461859)) (.fork (leaf 57465681) (leaf 133606435217507)))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 1129071441495734758279226654792)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 124801751244899))) (.fork (.fork (leaf 53746059) (leaf 67624059232283)) (.fork (leaf 43219853397) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 141303956283609)) (leaf 53286355050)) (.fork (leaf 54712833) (leaf 91818818592899))) (.fork (.fork (leaf 4489617) (leaf 470758843163)) (.fork (leaf 57088803) (leaf 130307497500845)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1109252612881106658073752371264)) (leaf 452368769771)) (.fork (leaf 55827081) (leaf 120409073868827))) (.fork (.fork (leaf 53002939) (leaf 62125695688749)) (.fork (leaf 39192829977) (leaf 138003542139035))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 985462537371051437238592258062)) (leaf 442032743119)) (.fork (leaf 55269957) (leaf 106115557138605))) (.fork (.fork (leaf 4522433) (leaf 478410187567)) (.fork (leaf 57990033) (leaf 136904835670185)))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 1198399711211152762293703704676)) (leaf 463107498759)) (.fork (leaf 56482521) (leaf 124808194449539))) (.fork (.fork (leaf 54139323) (leaf 72018749857795)) (.fork (leaf 47380054034) (leaf 139105066770555))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x34c06a80d9033a0a5c0d2821d053a0f1c0d9822505660aaa255c007002600441c4801701a603540f581db01b60d4c255806f00a611f41cf838b0706114c2388085011e01e2255c00b058a005c0ed805900ba110c18f84aa895f00040058009002a001c009800500220bfc16082c3059a0b14167836f06e2005c00d801d01a600ac06a81eb001a07ec101820d0066076c0ef80d701b2036c0ec833f03960714252815b02ca05bc0bc81830316064c1b9837506ee0de41c2838d07520d1c18d821d043e088c10781f9052a0abc06e81a5036e08ac14e82a101c606cc0d4823305560a640758197031e061c0be817302d2057c138814904ca04cc094811f022a12bc20084110962070c15982ad044a06d41db829f034e0a5c0ca828d031a06140bd827d02e2059c0ae827704de08440a382630262049c08e811302120944080820704820cec1df84ab01e608e40428093019a03b4100808f015e034411a82cb00e201d403b809f019208bc0fe834d06a6115c222839706ce0784237821b03e20ee416d8447042a10b422c803b076200f401b84388963002400a803303b2072415d82bf044e0f4c11444af801e004400b80d301aa076c06c844b008a01bc02e84ad040e0cec19e8450895b000c0078203041a09441298113020204741208127047204c41008263061a051c10c826f050e05740c2816702f605c2255c011002e076c19d84508953000400582ff060607ec101849901d203bc11e80ff048e08fc10280f1063603ac0fc823301ba038c11544a58002002c17f8301060607ec101820d02a2051c1318131024e04740898109094a07fc2548205068e0c6c10781f904da03740a2822b04c2038c0978233024a03ac08d80f1022208fc08380fe8953000400582ff03f6080c106849901d203bc11e82470492041c11f811101e2046c0758125046604bc07182610456051406e826d03f20d0c10744a58002002c1818203041a126407480ef047a0c741a28205041e091c1368107028a0444130811b025e0492253c0010016004c008830301a6035410180d9093203a4077823d064e0dcc103820504a2091a251c0010016002400a800700260044181836f01a603540f58203041a00cc06c80db03b2072c24c80e901de08f40ca819d034a127c0e482bb039a0afc11381cf03ae105c20183f70452087c15081a90342128c10e82970532069c0cb828f053e0a1c0da8185055a05ec15a8171044a059c1db842107f60574253831d068a1294102820f064e091c1378207028e094413181130262049c08e44a78002002c007800500220bfc18082c10586034c01680d503d6035c06c80db067e112c2498045059601bc035848f07ea07cc10d82d908591296000800b001e001c00980110712034c06a80d9067e0c4c192831d068a116423e806100de014a251c0010016003c003801300220c0c06980d50406083401980d903b20cfc0e5849901d203bc11e8387070a0e041fc820f040a091c0838111023604940978261028a09b4250816702e205ec0c28287032e0a440cf81a7053e06d415382ad056a08941db842109461294247806b015601bc0578045012a112c189832508b1129600280d3005e03540f580db07ea0d8410d847f078a07d411082fd05f60b94171843a8947002c007801101a6035406c833f00ce02dc03780c7008a02f42258313064a1162250c011059e005c06980d503d608340ed80d901b6057413b826f0422051c1c182630262049c08e811304a2081c19d833d0716114c23f8085011e01f224fc0010016003c003801300220c0c167836f01a603540f58203041a036406d833f093203a4077823d03860ab40da81af0352127c10e8391070e0e141cf8381043e083c102829d053e091c0d981a7020e0aac0cf81110566065c08d8225050e04941db83c7030a04bc0bd826102e205140b3826d04ee08441e1838308fe019c05b806f018e011405e844b06260c9422c449f8002002c00a800f000e004c00882ff06060b14167836f002e034c06a81eb03f6080c10681db01b2036c19f849901d203bc11e82970532069c0cb81ad053e0a1c0d9821f030a0aac1f3838f071a0f940bd82b3041e08140b88225048e059c1db810702ba0444137811b028e0494131812f026209840938145023a09b40898277021209441088249040e08fc193833b077e03c422980eb00ba0214073806f011e011403a844b08ae0c141a681f903fa0374117822a893b00040058009002a003c003801300220c0c167836f002e034c06a8203041a00cc0ed80d903b20cfc24c80e901de08f41f88405082a0fac1d583a9075a0ebc1f68227041e081410e821f0576091c15081070352044414c811b032e04940978261028a09b40ad816502de05e40c1849b032a0a5c0d3829f036a06ec0e082b30572089415f83b704520f4410c8287030a05ec0b8816702ba09dc1378211028e098c0988127023a044c1288207064e0cec1df845300ba0214037808f008a01dc225831308b1126e001800f0406083424c80e9031a0a140c2821902f60c340b8820102ce08dc0ae823f04de09240a3810904c6044c098812702391266000800b05fe0c040fd80df01c2039411880e303fe08ac18280dd03f1125e003801306de0dc401981d9039607141c3838f0756087410f822305320abc0d481b70541) (ReplayFast.packedGroup 6 0xcc0ed80d901b607640e581c5094a056c0b2816f02f2060c0c5819303fe12a425782050966083c1bd837d070e0e3c1d58343092e087410f822303f2065c14a82af01ba063c0d281b70456061c14e80e302fa06cc1198173055603ac0b480f102be08fc0aa82490296099c09a812b0242045c24e8401082212c40e182b3055a08940da83b7053e069c14b8195031a06140bd817102ce057413b81530422052413281330252047c08a810b04a6092c1038241064e0cec1df80f308a603b4066823501a208bc06481fd06a611aa24ec00f000e004c00882cf0712005c00f80d301aa076c06c84a508960114039806f011e01740318083093a081c193833b067a114422981e3089e12f40e182b3055a08940da83bf053e08440d38277052e059c0ca8171031a06140bd44bd8002002c0048015000a004417f830105820b0c00e80d3004a035401981e901ae03640ec833f094a056c0b2816f02f2060c0e482bb039a0afc0e784bb09260864165828509460f4c17b8229085a10240f0845e893b000c0078203041a094c12a81150496047c1208129047204cc1008265061a052410c8153050e05740c2816702f605c2259c009002a001c009801106de034c06a820d01b212940ad816502de05e40c1818b032612cc1c084a7043a044c14a811d034a049c0988263028e09bc0ae816702e205ec0c2818d032a0a5c0d381ad036612b410f83e3097112b60048015000e004c1b8829f036a12b4200841107d612c411181c3055912b60048015000e004c1b884ad0446101420a84b1038606f40db82a1093a06a41e682990432065c14344ad806607640e581c5055e0ab40db81c30542072415d81a9057e0a6425d8197050e0862259c0010016002400a800f000e004c002801105fe0c0416082c3059a0dbc1b8801d01a603540f5820d0066035c06c80db03b2072c0e284a502b605940b78179030612cc225849b008a02840ca806f015e067402d805d00c2018c0348099034a12dc2568391075a0e7c10f8223053a0abc0d981b705560a840d481a10332127c0e482bb039a0afc0e781d50976124c10c84a305960bdc14483d3085a061c11481e105aa05f40b9816902be09c40a48265026604a408f8115097a089415a84ab030a05ec13e817102ce12841d883b50872085225ec0010016004417f82c501a6009406a81fb0406037c0f480d9067e0f1c21484b508c2081c19c825303fa0924116823f046603c407544bb801200541e683d1044e105c114449f8006003c06980d50406083406c849901d2070c159849f055a089410c81b5078e0c3414f84b50402069c1038237033e08fc0cb8249031e094c0c3811502fa047c0b9812902d204cc0af826504e20522256c0010016002400a80070026001400882ff06020b04161836f06e2006c06980d5001a077c06b80d9067e087414b81a7035a06cc25c821f053e06d40dd81c1038e12b411183f107e6101420a83ed096211640e182b3088e06f411281b7054212740d483d3079a0bd414c822909260a3c15e82f7039e10b416c821b08360ef424544ad8002002c0048015000e004c17f838903f6080c106803303b2072c0e282af055a06dc0e182b5054208940d48299032e063c0c3817d02e605a40af8271029209940998129023e0454085824b048203cc0768235095a08ac06e81f9068611f42028415096112b6001800f00220b14167801703b61294071822f046607f40758339047212b41008207061a114c10c83bf050e08440c2827702f605c40b344b980120054003801306e200cc2018413075e12c4111849f055608640e083cd07a2089c11482bf057112de0048015000e004c1b7837101a60354106803301b207640e583b7067a089410382b504a206f408981b7023a049c0988263028e09bc0ae816702e205ec0c284ab043e100c20983af072212c4111821d05660a5c15581a7036606b2255c009002a001c0098371053a0a840d981a90956088c1d6849d043a0f3414c8219032e0a1a255c009002a00cc0ec82ad055606d4159829f03920aec0d382bf033e065c1438219079a0f441138417045112ce0048015001e001c009801106de0dc406980d503d6083406b80d901b612940ad816502de05e40c1818b03260f7c200841107d60f8c1ee84b10446087c0e182ad036a0a7c0d3819f032e063c0c3817d02e605a40af8271029209940998129023e045425983b70766089415982ab03660a740d2819d052a065410e818d073e0614250817b02e2059a259c00100160bfc0fd8203041a12cc0ca818d030a05ec0b8816702ba12ac1378343028e07e413180dd026208ac09380e3023a08cc08980eb021203c4124823e89670004005801105fe0b1416780d301aa07ac0fd8203041a037c06d819d052e12cc0d2821d053a0e7c0d982ab0566089425a820704a2094c0898249023a08fc09380f1026203ac1318233028e08b413781fd04f20d34108838307860d4c23f8471013602bc05444b5800a004400b80d301aa07ac0ed80d901b60cfc19d83c108a60174042806f011e011c03a807d08fe0d3c22b832108a912ae000800b00220bfc16282cf01a603540f581fb0406083406f80db094a057413b826f0422051c1318131024e0474089810904a20924103823f067603c4075823301c608b411581fd01ba0d3425581f88967)) (q (ReplayFast.packedGroup 5 0x12940ad816502de05e40c184a906260c941ad831d068a08141078247093606540ce81a5096e12e410f84a7093e088c1f88405082a0eb422c84b1043a01dc14b808f034e021414f84ad036a06140dd817b056605c4112816702ba09dc1378211028e098c0988127023a044c128820706760efc229449f8002002c001800f000e004c1b7820d006607640e581c509520d6c1a2820f0972087c25382af093e06dc0e482bb0542073415f81a9039e075425d81a10432066414484af030e04540be811f02e604a40b4813302be09941388148894f00040058003001e001c009801106060dbc06980d5041a0364252815b02ca05bc0bc818309520d6c18e8345040a083c24d81950972087c1c084a7043a044c14b811d034e049c2568131030a098c0bd814702e209bc0b3815c895f00040058009002a000c00780070026001400882ff06060b0416182c506de0074069802501aa07ac0fd8203006607a406b80d901b6076419f81cb093203a4077823d094a056c0b2816f02f2060c2548313064a0d6c18e8345060a081410781f9048e126c06e8195045606740d284b70972087c257821d075a0e7c25183d305ea08a42508185050e065c0cf81a7053e06d415682b5044a0f1c2148459096a01dc103808f04a6021c124823f01e208dc075820101ce0bdc216822f03c207f419c8460894300040058003001e001c00982ff06020c0c16082c3059a0dc406980d50406035c06c849901d203bc11e84a502b605940b784a906aa0c741a28205041e091c0bd827d02e2059c25083b1076a085417c8439086e0b5416b842d086a10ac01a803d007112be000800b002a000c00780070026004418182cf06de0e2400b80d301aa080c106803303b603640ec833f0396126407480ef047a12940ad816502de05e40c184a906260c941ad831d068a08141078247093606540ce81a5096e12e410f8297034e0a7c25681b5030a0ab40bd82b502e208940b3815d04ee09bc108814704c604c4093811d02260944103833b077e114c02e808500de023c029807708b20fc41e3847c893f001c009836f0972087c0e1849f055a06d225cc0010016000c007800700260c0c252815b02ca05bc0bc818309520d6c18e8345040a083c24d8195033a06941c884b9043a06cc14b81ad034d127e000800b0006003c008830301a603540f5820301b2036c24c80e901de08f4252815b02ca05bc0bc818309520d6c18e8345040a083c123849b032a06740d284b7053a0a7c0d981a7055612e414b821d073e0e0424f44a98002002c0048015000e004c00882ff06020c0c16282cf06de0dc400b80d301aa07ac0fd8203041a) (ReplayFast.packedGroup 1 0x2002c00480150006003c003801300220c0c167836f06e2005c06980d5040608340ed80d9067e126407480ef047a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x2040040005000040001000090000020040400010042000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040040005000040001000090000020040400010042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x125c0d3819f032e129c0c2817b02e2059c0ae8153029204fc09a812b0242045c08684a301d208dc11f835b063a0d1410c8205041e126c124819502120a140898183023a05e4093816f0262059409d815b04da0512251c00100160bfc18081fb01be0384072823101c607fc115830501ba07e224bc00700260dbc1b88497036a0a7c251821f075e088a24dc0070026067c14b8197043a129c1c8818502f605c40b3815d0936127c24e44a380120054003801306de0f2c1e78033094608a415f8497036a06b414f81b3043e0aac20181c10572089a256c0010016002400a8003001e001c00982ff06020c241b7837107960f3c0fd82010406037c0708033094608a415f8497036a07fc2258231008a028405d80e900de02bc063823700ba017c0488099016a08fc1248109022604740938131027605140a7815902c605b40bb81810506064c0cd81a3095a088c25081a7035a0a7c0d9821f0556100c0e082b9044d12860038013033e065c253818502f605c40b3815d02a6052409f81350256048408b810d093e12841c7820f04da12ac0ad818302ca05e40b744a1800e004c1b784a1043d12b6003801306de125c0da83ab075e083c10f826d053e056c0d38165095605bc0c18178892f002400a800700260dc41e583cf0066125c0e184a304520afc0dd82ad0382088c15c8405044d12a60048015000e004c1b883cb079e00cc2518229057e10041f5822704460ae40e082aa895700040058009002a000c00780070026004417f82c5059e0c241b780d301aa07ac0fd82010406037c06c80db033e065c253818502f605c40b3815d04ee09bc1088147027a04cc094811f022a042c129824b040e0904193833d047203ac119822d03fa0d3425583e3043e0a6c25481b08957000c0078311002e076c10c844b050a01140ca806f052e017410e838b08a512a600480150006001c009801105d60dc41e583cf002e034c06a81eb0066076c06c80db067e128c11482bf08020fac113822305720aa40e082b1055608940d983bf053a114c0d2805d010a0a54037808f043a011c03a839f08aa115a253c009002a000c007800700260c441b7837107960f3c01984a304520afc0c68287032a08640ce840107d60f8c0d282270446087c14e82b90366070415544a58002002c00480150006003c003801305fe0c24188836f06e20f2c1e781fb0402080c01984970386128c11482bf070a0e341d483470636087410f8223041e07e415680dd036a08ac14f80e3034e08cc14b80eb032a08e412081010212044c08e8127026204ec0a2826d02b605940b781790306062c142819304320a5420081a5044e0a7415c81b303820aaa251c0010016002400a8003001e001c00982ff06020c0c184831106de0dc400b80d301aa07ec100820301be03840ed80d9092e070c20a84130822088c10f8219055a06d414f81a7033e065c143818502f605c40b3815d02a6052409f81350256048408b810d093e126c24e81ff089608c424c8045014202ec074806f015e031c11b805d00be024404c80b5047e1284102837306ea0d1c18d820f03f209bc06e8147045604f40718133046604a4075811f04720454120810104a6081c19e8450894300040058007002609240848113023a049c098813b028a053c0ac816302da05dc0c08283032612841c28347043a083c14b826d032a056c1428165030605e40b744a18002002c0048003000e004c00882eb0712034c06a81eb01b2036c19f845509420d0c23e839f0702115a250c0010016000c00780070026004417f82cf0612005c06980d5001a07ec100820303b6036424b81f9087a03741c3822b043a038c14b8295046606540d280eb050a0a7411c8183036609040bc82ab049605bc159825502ca08941038275076e0c9c10883bf08a51276000800b0012000c007801105fe0c0c16282cf06120bac00b80d301aa07ac0fd82010406076c06c80db067e0c741a28305040a083c0fc826f01ba051c115813d01c608bc09980e503fa04a40748339023e08dc08a823f049204241298113040e0474193833d024e04c409d814504da056c13b8165042205bc0bc8183050a065414b821d073e0e2c229805d010a01bc047804700ea115422b449b8002002c001800f06060c24100820309360c74102824d093a090c11d80ec893700040058003001e0c041848201040607fc2258499046a0114076806f0476017424d8242893f00040058003001e001400882ff06020c0c162830901a603540f581fb0402080c06f80db069a0c8c0fe822d093e081418d831d03f207fc22580dd008a08ac037822f00ba08d424d80ed048608ea24fc0010016000c00782ff06020c240fd820104060934121823b01da1274117822b01ba07e4182834303fe083c119826f01d6051c11c813d048204cc12581290216047c08a449d8002002c001800f06020c24100820301ce08d407581ff04720d14120820f049609bc0858147022a04f408f81330251126e000800b00260c0c00b80d301aa076c06c8103049a0954102820706e60dd419e8450893300040058003001e004417f8303058a0c240fd82010406037c19d8339040e07f412a822d020608cc12180eb047608e40768241046a092c117820504560c6c06e81f8892f002400a83cb079e00cc0ec81c905760afc11384170451) (q (ReplayFast.packedGroup 3 0x69424b820f070e0d0c10e81f9052a03740c9822b0316038c0c1823302f203ac0b7823902ca09040ad824b02a2042c0a38115027a047c0998128892f00040058003001e0c0418183090402080c24b81a7033e065c253818502f605c40b3815d02a6052409f81350256048408b84a301d208dc11f849b03fe129424c820504920424089811d024e04c409d814504da056c0b2816f02f2060c0c58193033612ac0d144ad8002002c001800f06020c0c1888497034e067c0cb84a7030a05ec0b8816702ba054c0a4813f026a04ac0908117093607fc2528499040a12b410c449b8002002c001800f06060c2418882010406) (ReplayFast.packedGroup 1 0x10016002400a8003001e001c00982ff06020c0c184836f03f60804101849b03fe129410284ad07c612a410f81b3053a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x2040040005000040001000090000000040800010042000260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040040005000040001000090000000040800010042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x11aa24fc0010016002400a8003001e004417f830106060b1419683d907b60f541ff840f002e034c012803101aa07ac0fd81ff0406037c0ed81e901b2036c24f849d040a128410e839f070204241288249040e08fc19d833d01e203ac119822d03fa0d3422b8075011e0214043808d08a6119c22f83a5078207dc20c8490892f000400580150006003c00882ff06020c0c16282cf065a0f641ea801701a603540f581fb03fe080c06f81db01b2036c24f81070222046c092812f0272050c24e82050936083c13584a1043a0e7c1c0815b04ea09b41088145027604c4093811d022604241288249040e08fc19d833d071603c422980eb010a08cc047822d00ea07f41a68456894300040058009002a000c00780070026004417f830106060b14167836f06e20e24196835f07b20f541f483e1002e034c06a81eb03f607fc101821f0446037c070823101d2076c06c80db0932127c083811102360494097813902861274102849b041e09ac0ac816302da05dc0c084a1030605e40b7816502b609d41368211028a04ec0988127023a044c08482510492081c11f832706760cf4078823701d60804119830d045a08640fe8283069a064c14a81a5053a06cc15582b3044a0efc229805d010a01bc047805300ea11f41cf8456893700040058003001e001c00982ff06020c0c196835f03f607fc101849d040a0e1c1a1821d03f2037411580e3046603ac250818302f205bc0b2815b02a2051c09e81330252047c08a810b0936092c10c8241061a08e410044a1831612840c944a380120054001800f000e004c00882cf06de0dc41af83e907c2005c06980d503d6087c11181db01b2036c136815b02ca05bc0bc81830316064c0cd81a3053606c415484a1043a0e7c1c084a3055606cc14e81a5033a06540c68285030a08640bd849702e20ac40b3822502ba09dc1db83c704de08440a38383078604f423f813300fa04a4047811f010a045412982070676114a251c009002a000c007800700260044167836f06e20d7c1f483e1002e034c06a81eb043e088c0ed80d901b612640e182ad036a0a7c0d3819f032e07041598497044a08641db83c7050e06140bd817102ce057413b826f0422051c1c183c3027a11fc099807d0252023c08f8085022a094c103833b08a5128600480150006003c003801306de0dc41af83e907c2087c111849903860ab40da829f034e0a5c14a8195034a0a1414e82190366125c0e082aa893b00040058009002a000c00780070026004417f830105860b3c1b78371065a0f641ed83d707aa0ffc20783e907c2005c00d801d01a6009401880d503d600340fd81ff0406087c11181db03be07a406c80db0932070c15681b5053e069c24f81070222046c092812f0272050c1b98375070a0d1c18d821d041e07e414b826b01ba06540ac822b031a058c071818502da08cc0bd817701d605c40c0816702ba09bc0a3813d026604a408f8115093a089c2508241020204241298113040e047419d833d08a2049c0428093019a04c404780af01a204ec038807500ee028c05380ad01920514233845f04da07dc20c81e1089a09dc1a6821108ae0d4c1d3839709220efc237841f0772111c22c44a18002002c00480150006003c0038013000a004418082c105860b14167836f06e20cb41af83e907c2005c00e80d301aa07ac0ff821f0446076c06b80d901b6126424f80f3047203b41008235061a0b2c117821903fa0a14141834d0672060c0c9828d02f20a540b781a502ca0a740ad8275036609b410882ab028a0d4c0e082b302760ae41128131039a0edc09381cf023a044c128820708a2024c057809f088a0d9c0f0821b05b610b224ec0010016002400a8003001e001c009800506020dbc1b8832d06be103c1f483e101a603540ff8203043e088c06b83d3079a0bd41148219050a0a0c0c1819302f20a540b781a502ca0a740ad81b304da0aac0a2813b0262049c08e81130212040412080f3093a03b411a449f8002002c001800f05fe0c04181832d03f607fc10180df01c208c407480ef047a03fc123823f040a03c418d80eb03f208cc06e80e304551276000800b002a000c007801300220bfc18082c105860b1419683d907b6005c00e80d3004a03540fd81ff0406076c0f480d90932070415981c7044a0af41db81cf093a0dcc1ba831b03f2037411580e3045e08cc0fe80eb067203c411c823f040203fc17b8251085a081c0f0845108be024c05780a6893b00040058009002a000c00780070026004417f830106060b041618389065a0f641ed83e907c2007401281fb03fe080c06f80e1046203a4077823d03d211f41028053048e09240378251047e018c10382370676080422f82f703c210b224dc0010016002400a8003001e001c009801105fe0c0418182c5059e0dbc1b8832d07d20f8400b80d301aa07ac0fd81ff0406087c11181db01b2036c24c837b06fa0d0c1a381f9040a0374125822b0482038c079823301da03ac11a80f1045e08fc0fe8249067204241298113040e0474193833d024e04c409d8145029e056413a8163042205b41a9817703020a0c0c98295034a0a740d982ab056608941df846b08a6032406880cc8933002400a83ff081e00cc0ec81c905760afc11383d30451125e004801507fe103c01983cd07a2089c11482bf0571) (ReplayFast.packedGroup 2 0x81424d820f094208741cf8381092e05940b781790306127c089811d024e04c409d814504da128c124823f01e208dc075820104660c34071822d043208ac0fe8287050a03741a68339030a06540fc845702f6067403a8171034a023c0b3829d0102022413b81b304220aac1c183530566110c11283490786)) (q (ReplayFast.packedGroup 1 0xdc4196835f07b20f541f483e1002e034c06a81eb03f607fc101821f0446037c070823101d2076c06c80db0932070c15681b5053e069c0cf8197093a) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c00882ff06020c0c16282cf06de)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x2080040005000040001000090000020040000010042000260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2080040005000040001000090000020040000010042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1832b001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x80000000000000000000000000000000800000000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc1c185838901a603540f581fb0402036406d833f092e041c088811b024a04bc106844b04c20c741a28305028a081410781f904da03740ad822b02ca05bc0bc8183050a06542598131024e04740898109049203e411c80eb01ce08bc0fe834d096e11f41cf84570642115225bc0150026004406980d501b20cfc1f383e508ad12d60058009002a003c009801101a6035406c833f07e20fa41f684590626112a259c00100160054001800f000e004c008830b06de034c06a803301b2076419f81cb09620834225826306260c941a2814708b209bc1f8815d02ce05c40bd8185050e065c0cf81a709660e441e3821f044a0a7c15a82ad036912ce003801307120874255847c8963002400a800f000e004c008836f00360074069802501aa07ac0ef81e901b2036c19f83db07fe103c1f083d508ce117c253821f083207840e1844d055a0d340da8457053e0e7c0d382970439128e000800b00120054001800f000e004c0088303061e0dbc1b880d301aa07ac01980db03b2072c0e2849704a2044c08e8127026204ec0a284a5043a0e441d68387070a0e7c10f8223041e0814157826d036e056c1508165035205bc0d081790332060c25184af04320a240c3817d02e605a425883ff081e129a258c00b0006003c00882cf0616034c06a81eb0066036406d81d9067e072c1068263028e09bc0ae827902ce08440b8838302f606141438197033e069c14f81b5055a0ad411283b7078e11fc03380b700de031c02280bd08960c4c19284588947000400580150006003c00882ff06020b1416783070616034c06a81eb03f6080406f80d901b6070c15681b5053e069c0cf8197031e061c0be817302d2057c138814909460f7c1ad835f07ba07fc106826304ca051c099826f095a04a413c8195023e08440ce811507060694129829d049206cc07c82ab04720acc075822504660f1c116847f03fa026c1a68353015e02a423844a38002002c00a8003001e004416182cf06160c3c00b801b01a6009c01480d503d600340ed81df01b2036c19f8219050a0a1c0ca8185033a05ec0d28171053a059c0d9815d04ee128c155826f0422019c03e80b70566051c1c1806f011e031c1128263007e013c04480b9017a03041db83c7041a0cb41eb843d08b2111c1dc81ef08de11b41b1835708ee07b423a44a580120054001800f000e004c185830f06de0dc4255821f094a088c202841507d60fa41d584a70432083410781c304c606f40a381b704de0a840ae81a902ce0a640b8819702f60a1c0c244a58002002c00480150006003c17f830106060c1c18781fb040200cc0ec81cb038a0abc0db82a103520a640cb84a507fe103c196835f094e07fc10c81c3055a06d414f81a7052e0654142818302f205bc0b2815b02a209b40a3820f027a0d0c1a3813303f2081409480dd023e08ac08a80e304a608cc12480eb01f208e2252c0010016000c007830306160c3c1068263028e05440ad816502de05e40c184ad032a0a5c0d3829f036a0ab40e184af04320a1c0c2817b02e2059c0ae826f041e0d141a3844b040a0114252806f00c912be00480150802104425344ad8002002c001800f05fe0c041818307061e07ec100818d050a061410c817b06b605c40ff816702ba054c1378149041e09941a18347026607e4102812901ba047c115811501c6094c119824901d603e411c44ab80120054001800f000e004c185830f06e2100c20983e307c20ebc1c784a704320834111820f0386098c1568147036a09bc0d7815d0352059c14c8171032e05ec14381848953002400a800f000a004406980d503d6036406d833f08961274200841107c608741cf84a7056608941e3847f069e115c1908454894f002400a803303b2072415d82bf044e0f4c11444a58002002c001800f000e004c17f8301058a0b3c183801701a603540f581fb0402076c06d837b06fa0e1c1a18345043a07e40ff829901ba065c115818f01c6061c119817d01d605cc11c816901f2057c124815504a6052c08a8267023e04d4094812b026604841328117029209540a9824b04f203ec108823b08d603b41a98235045e07f2251c011059e034c06a81eb01b2036c136826f04ee051c108849b032a067414b81a5043a0a741cf8383036611fc15583c705660892250c0010016002400a8003001e001c009830f06de0dc401981d9070a0e341d48347063a087410f8223041e09b40ad816502de05e40c1849d07fe103c1af8219050a065414b81a7053e06d415681c303920aec15f822707a608a224ec009002a000c007830b00660764106844b04c61004208814704de05740b3817102f606140c68195052e069c14f81b5055a070c0e482bb057e089c1e98228892f00040058003001e0c0418183070402125c074823701ee091c24e8205063a07fa24fc0010016001c009801105860e2400d80d301aa00340ef80d9067e0c9c19d833d09320174042806f011e014c038807708fa0de418e844708b11276000800b0006003c17f8303060e07ec100849701d208dc07b80ff048e03e41028239063603ac0fc823301ba038c115449b8006003c185830f0276098c0a2820d04da0d7c0ad821902ca0a140b7818302f1126600b80d301aa076c06c833d08a5125e000800b05fe0c040fd80df01c2039411880e303fe08ac18280dd03f1) (ReplayFast.packedGroup 6 0xdc424b84a3094a088c143818502f605c40b3815d04de051c24d8131024e04740898251040e0e2c1e08211044a09d41598165055605bc0d98179053a060c0d28285033a065224dc00700260b3c1b884a3094a088c09d849b028a0654136819d04ee0694108829d078606cc11282b3055512be001800f000e004c167830b061e0dc401981d90396125c08381110236049409784a3094a088c25784a7043208341448261030e05140be826d02e612640b4820704a2044c08e81270262098c0a3826f02ba09e40b3821102e20f0c0bd8225030a0ad414382ad032e06d40cf829f034d12a6001800f06160c3c24b81070222046c092812f0532065c25484af04320a1c0c2817b02e2059c0ae81530292129c106826104ca05140998129023e045425b84b3041e09b41378499028e081c13182510262044c093811c896700040058301068a12cc0ff44a7801200541ff840f094d12a6000800b0006003c003801306020c2c1878371092e041c088811b024a04bc252822303860ab40da829f034e0a5c0ca818d030a05ec0b8816702ba054c0a484a904320d6c1af81ff041a09841328145026604a408f8115096e12cc107826d04de12640a3820704c609440988113024e047225bc10904a6044c103811d0932049c0a88131028e098a254c00100160c04142818302f205bc0b2815b02a2051c09e81330252047c08a84a9041e0d140ff84b30212094c0898207023a12dc093814f0262051409d44a9892e041c088811b024a04bc09c814304d6126c25b8131040e049c128811d022512de0038013059e0dc425184a50446056413a8163042205b41df8177044a060415982830556064c0d98295053a069225ac009002a000c007800700260c2c24b81070222046c092812f07c20e3c106820f04c209b40a2449980120054001800f000e004c167830f06de0dc425184a50446056c0b2816f02f2060c0c581930932087c201841307c60e442538219043a070c14282ad032a06d414b81af034e06a40d682990366065c155828705660614112817b077e05c4108816704ed1266001800f000e004c167830f06e200cc0ec81cb038a128c2528223055e06dc15081a9093208741e0838b044a084415a8277055a059c0da8171053e05ec0d38185033e06340cb8195050e067410c81a5095e0a7415982ab03651266001800f000e004c167830f06e2128c2528223052a0a640d28197053a06cc1558499043212bc0e182b3055a08940da83bf053e08440d38277052e059c0ca8171031a06140bd4499800e004c1678371006607640e584a3094a088c1428287032a061414b817b034e05c414f8167036a09dc1568211056a0efc11244a580120054001800f000e004c167830b061e0dbc24b81070222046c092812f0946101420a83eb07d20eac1d683af094e0864106820f043a087c0e18261037a05140db826d0542056c0d48165053205bc0cb8179050e060c0c2828502f606540b8829702ce069c0ae8277053e09bc10881b5028e06ec13182b30262089409383bf023a081c08982508947004406980d501b2125c25183270702081c10e8251022604740938131027612940a244a38002002c00480150006003c0038013000a004417f830106060b14183830b06de0dc406980d503d607ec10080df01b2036c19f8497020e044408d8125025e128c103833b067a126402e808501260334037808f015e03440208043008a011c024804b00a601d403b807d013e028c05380ad019212d420883eb07c60d6c1af84af0446087c0ff820d038609841568145036a0a7c0d384b7070e0e141cf820f040a12a40988127023a044c084824901f208e40758233045a07f41a6845706421152254c2630952051c155826f0366057414e8167034a05c40ce817b032a06340c244b78002002c001800f00260bfc18182c5059e0c1c00b80d301aa07ac0fd820103b6036c10e8297032a06340c2817b02e2059c0ae8153029209940998129023e045408584b70212044c08e81270262098c24e84a1028e083c102815106f60df41a1824b04ee07e407d821101ba08ec235822b01da0d4c11a822f03f912de000800b0006003c003801300220bfc16282cf060e0e2400b80190036034c0108023004a03540f581fb0402076c0ef81e901b2036c19f810101f608ec07682350966083c23e826d06ea0ddc1bc831b02b609dc0fc8165042203740b7822b02f208bc0c1827f03fa062c1a683530326115c2218295072e077421f81a508d611bc1ac829d042e06cc16882ab08920acc11284b70772119c24f81e7079211740f2845a896700040058003001e0bfc181830703f608041a1834703f2081406e8249045603e4071823901d608ca25ac0010016002400a8003001e001c009801105fe0c0418182cf060e0c3c1b8801b003a034c012803101aa07ac0fd820103be07a406c80db067e125c08381110236049409781390286086425a822309660f6c1ff840f07c20cb41ea84b108ce117c0ff819503ee10640f08285089a060c1a6817908ae05bc1d3839b073e0e5c0b28491096e084413a814f04d60514107813b06860d1c09881f9040a049c06e811d0456044c07181090466092407580f9047112de0058013059e005c0ed846b08de0df41dc841f093d12ce000800b0006003c0038013000a004417f8303058a)) (q (ReplayFast.packedGroup 2 0x129411182af036e0a840d481a1033212a410e8387041e09ac25781c3055a06d414f81a7033e065c0c7818702fa05cc0b4849b04320d7c1068261028a09b40ad849902ca081c0b7825102f2044c0c1811d024e04c4131814704de12b413c8195042206741e181a5044a0a7415982ab0365126e0038013059e) (q (ReplayFast.packedGroup 1 0x12d410e84990956081c0988251024e047408944a38006003c0038013059e0c2c1878371006607640e581c5092e041c088811b024a04bc09c81430946) (ReplayFast.packedGroup 0 0x3801306de125c251821f0722))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x2000040005000040001000090000020040000010082000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040005000040001000090000020040000010082000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7242518225039a0afc17b83b7039e08a42168429080e10540f082d9044611941578063014e033c0db806f015e034415080530126032c0d484a7043a0a640cb8287030a05ec0b88167093e044c08e81270262098c0a3815102b609dc0b2821102de05e40c18285051e086c205836b077611ea24fc0010016000c007800700260bfc180830307120c640fd81fd03fe042424f820508fa09241a180f903f203cc06e80ed045608d4117449f8002002c001800f0026004417f83010632005c0fd81fd03fe076c1b98375063607e406e822b045e08d407680f301f203fc128820706761142253c0010016000c00780070026004417f830106060c64197801701a603540fd81fd03fe037c116823301d603c407b81db01b2126c1008309041a0e1c1c28381041e08141378247028e098c0988127023a044c128820706760f0422944a18002002400a8003001e001c009800500220b0416182cf06e20d7400e80d3004a03540f5821f006607a406b80d901b6076419f81cb038a126c100830d059608640ae816702e205ec0c28287032e067c0d3829f036a125c0e182b50392128c11281cd057e0bdc1db81cf045210b42148407082a07841118465055e021c0db808f054201f40d481a10532066410e8289073e0e041e3818702fa05cc0b4827904220e0c1e1847e892f001c0098371043e06f415681b704460a841d681a90532087224dc0010016002400a8003001e001c00982ff06020dc418c832f06ba07ec0fe81ff043e037c116823301d608e407c849b0212044c08e8127026204ec0a2849707a60f341e58219041a098c0a384a102ba059c0b8817b030a0a1c0cb819f034e0a7c0da84a7055a088c1d6849f0439129e0048015000e004c00882cf06e2034c01280d503d6087c01981e901b2036c0ec833f039607140e182b50392089415f83b7045210a4203841504460abc0db82a10352068414c8199043a0a241c3839f07020f1c0c3820f02fa05cc0b4815f04f209c4108814907060f0c132847f026601f4094808f023e021c08a846704a60cec10344a18002002c181815304de052410784a1068e081224fc009002a001c009821f006610541d58229041e0afc13781c902ba070c0b381bd02e206dc0bd82a1030a06a41438299032d125e000800b00120054001800f000e004c1818371065e0d7410f8497036e0a840d481a10332127c10284a702ce05c40bd8185031a06540ce81a5053a06cc255821d0532065c143849d0432088c1e88311093208340a382628957002400a8003001e001c0098011059e0dc4197835d002e034c06a81eb043e076c06c80db075a0e1c1cf83810446083c15584ab041a098c0a3826f094a0ab40da829f034e067c0cb818f050e061c10c817d07a205cc25181690566057c13c822504e208441db83c702920e0c1e1826508fe04cc03e8129011e047c042811504a6081c19d8452894b002400a8003001e0044167835d002e034c06a81eb0066076c06c80db03b2072c0e182b5094608941e883b7078e0864144818702fa05cc0b4815f04f209c4108814907060f0c132847f026601f4094808f023e021408a8253040e0cec22944ab80120054001800f06ba087c18883cf0432128c14381c3032e0ab40cf81b5053e069a253c009002a000c0078011059e0cbc1ae80d301aa087c06c815d02a60524250820d06220f3c10c84a30386129c11384ab036a0a7c0d384a5041e09b4137815b04ee051c0b28211027a05bc09981790252060c08f8285022a0654129819d052e081c0d2821d064e0cec19e829d095206ca255c009002a001c0098371006606ec15681c104460ae420a82bf045112a6003801300220dc400b80d301aa07ac0ed80d901b60eb41cf83830716088c22982ab010a0acc047822500fa0f1c23f44a780120054003801300220b3c1b8801701a603540f5821f03b6036406d840507ee088c15681b5053e069c252820f04da09bc0ad8277028e0594108813d02de04cc0bc81290306047c1428115032a094c14b8207043a0c9c19d833d07060e2c1fc847f08a601f40478084894b00040058003001e001c00982ff06020c640fd81fd03fe0e1c1a1821d03f20a5c06e819504560a141178183046a05e4076816f0476059407d815b049605440858147022a04f408f81330251128e0048015006607640e482bb057e089c20b8228894300040058003001e0bfc180831903f607f40ff826304ca051c099826f0252083c08f8343022a07e408580dd049608ac07d822f047603b411a449f8002002c00480150006003c003801306e20cbc1ae821f006607641c283a9068e0874111820f053209b40cb815b02ca05bc0bc8183093a06140bd817102ce0574137814704c6083418883cf04320a140ca8297034e0a7c0da82ad0386072415d82bf044e105c114449d80120054001800f06ba087c01981d9031a0a1c0ca8219052e0f440d3829f036a0ab40e181c905760afc11384170451126e000800b0006003c17f830106060c640fd81fd03fe040412480fb040a08ec18d80ed03f208d406e822f045512660048015000e004c10f8033080a10541d583ad044e08a4107821d057e09bc15c815d0382059c0dd8171036a05ec14f8185034e063414b8194892f002400a800700260dc401981d9039607140de82af0386088c15d8405044d) (ReplayFast.packedGroup 5 0x10341e98085095a023c210807f091e0fd40f9821b05b210b2255c0010006003c0038013000a004416082c3059e0cbc1ae8017003a034c01280d503d6087c01981db03d2035c06c80db03b20cfc24d820106120c34165820d043212ac24e815b02ca05bc0bc8183050a06540ce81a5053a06cc24f821d070e0e7c1c0820f02ba09dc1378211028e0e0c1318131024e04740898251040e0cec19e838b0952114c0e482bb010a024c0e6808f015e073c03e80a708fe0fe42568227080e0bdc22f81e10859127e00480150006003c003801300220dc4197835d01a6035410f80d909360804184830d041a0864255849d02b605940b7817903060a140ca8297034e0a7c0da81bb093e083c24c822307e20fcc202841507da12b40e182b3092e08940cb83b7050e06140bd817102ce0574137814704c604c4093811d02260944103832706761292256c009002a00cc0ec81c905760afc11383d3045112960008003001e004416182cf06320d7400b801b01a6035400681db03be036419f849b04020c3410c849d03860acc24b8225032e0a1c0c2817b02e2059c13b8211077e114c04280b3011e031c03880770186116424383b9088d126600480150006003c00882cf065e0d7400b80d3004a035410f803303b607a406c81d9067e072c0e2849b04020c24186820d043212ac24e82af055a06dc0e182b505420aec11281a9076e0a640cb8287030a05ec0b8816702ba09dc251826f04220f4c0a3822704c610840988127023a044c1288207064e0cec1df8453012602bc0538467066a118224fc00b00120054001800f000e004c00882cf06e20cbc1ae801701a603540f5821f0066076c06c80db03b20cfc0e581c509360804184830d041a086424e837b06fa0eac24f8223055e0ab40db81c3056a0a8415d822503520edc14c8197050e06140bd817102ce057413b8153094608440a483d304ca089c09983f708420fec094811f022a094c103832706760efc2298085019a023c068807f0192123c1b1846a893b000c007832f09360804184820d0956041c088811b024a04bc130814502a209b40a3820f04c6127c0988109024e047408944ab8002002c001800f05fe0c04181831903f607f40ff80df045a08cc07580f101ee03fc12380f9040a03cc18d80ed03f208d406e822f0455127e000800b0006003c17f830106060c640fd81fd03fe0d0c1a381f9040a0374124822b01f208bc07980ed0469128e0008009002a000c00780070026001400882c105860b3c1b8832f06ba0074069802501aa07ac10f803303d2035c06c80db03b20cfc0e581c509360804184830d0596083410c81c3056a)) (q (ReplayFast.packedGroup 3 0x86424f821d075a0e7c1c08223055e06dc15081a903420664144818702fa05cc0b484ab02ce05c40bd8185050e065c148819f034e0a7c0da82ad03860ad40e48225039a0edc1e381cf0946128413c840d07a6084425683830786108423f807d0136023c057808b0156122424783bb03e6086c16c842c8947000400480150006003c0038013000a004416082c306e20d74069802d01aa07ac10f803301ae036406d81d9067e072c0e2849b04020c341658219093e08741d6839f04460abc0db82a103520684255816702e205ec0c28287032e0a440cf81a7053e06d415681c3056a072411281cd076e0f1c0e784a3094e) (ReplayFast.packedGroup 1 0x8009002a000c00780070026001400882c105860b3c1b8835d01a600b406a81eb043e00cc06b80d901b6076419f81cb038a126c100830d0596)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x40000000002000040009001040001000490000020040000010002010260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000000002000040009001040001000490000020040000010002010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x589)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x2020220 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xb3c19b8339002e034c06a81eb03b6036406d834d06e60dd41a3820f04da09bc13b81470422098c1a98131088a049c04f811d015e044c0498251040e0cf422844ad8002002c00a8003001e001c009801105fe0c04181838906320cbc1ae83370672034c01280d503f607fc0f480d9067e0814251805900de014c02b847d091a0d0c20381f908be037419e822b040e038c1298233049203ac07c82388957000400580070026004418183710672034c06a81eb043e00cc06c80db03b20cfc1a681cb038a0eb41c2839f0702088c10282af036e0a840d484a300b20204037808f008e01d425084568933002400a80070026004419b833901a6009406a821f006607a406b80d9067e101420a83ab044e08a410782bf04d60ae40ac81c102c606ec0b681b502ee0a7c0c081a705060a5c0c98195052a0a140d28183053a05e40d9816f037205940df82b102b60adc112826d057a0edc0a281d108be04ec1a0825b04160b2421882e9085d129e000800b00120054001800f000e004c00882c3059e0c6419b8339002e006c0698025006203540f5800d03b6077c0f480d901b60cfc1a68261028a053c0ac816302da05dc0c084a707e2101420a83ab07da083c21e826f028e098c0988127023a044c1288207064e0cf4229845108ae116423083a3077e0d2c1cb844703ee12441b68468894f002c00a8003001e001c009800500220e24197835d066e0ce4069802501aa07ac0f480d701b2036c19f834d094e0e041ca832908fa117c230837b06fe101c2388423091912a6000800b00120054001800f000e004c002801105820b341c48319065e0d7419b833901a6009406a81eb001a087c01981e901b2036c19f834d04e6058c0b68177030206240c884a508ae0e4c1d383f707360e7c1cc8227043a0a6414981970346063c14d8187036205f425384150756083c21e826b062a09d40b2816f02f2060c0c58193052a069414e81b3037206fc15b84a904320bcc1e8831105e208a410682bf057a098424c82b903a6051410481c1056210cc13681bb044a09dc15283b702ce088422f827b05ce0b841b2848508e6084a254c009002a000c007832f043e00cc1428287032a061414b817b034e05c414f8167036a09dc0dd826d0382051415c8261057e08341e78228894f001c00983710446127415444a580120054001800f000e004c0088371065e0d7419b833901a6009406a821f006607a406b80d903b20cfc0e5832707020ca4103821d08be11841288299080e044c0cb811d031e049c0c3813102fa04ec0b9814502d2053c13c827502ca05bc0bc81830316064c14a81a5053a06cc252820f0756088c24682ab0842089415a82b3055a07240da82bf053e08a40d383d1052e08640ca8284894b000c007832f06ba09b41378277028e059c1318171041a05ec1888185050e0862250c003001e0014008832f06421152251c0010016002400a8003001e001c009801105fe0c04167837106320cdc19c801701a6009401880d503d600340fd81ff03b607a406c80db067e0d34222844107360da41d08353062a0cc410881f901ba08ac071823301d608e407c82490946117c23183b7094207dc1118405082a0eac248843d00da01bc01f44a38016000c0078007002600140088319065e0ce406980d503d6003406c80db067e0d34031808700de023c01f804700ea10f41c3821d0532065c0c7818702fa05cc0b4827902a60524251820d04ca04cc094811f022a094c103832708ae0c8422a44a38012000c0078011065e0d7419c80d301aa07ac06c80db067e0d3418882eb043211541438457030a0c9c0bd820702e2094c0b3811504ee047c0a88129028e04f409944a18006003c197835d01a6035410f803301b207640e583b7067a089410382b504a60ab408a81b5023e0a7c09481a70266067c09e8197028e063c0a8818704ee05f40b3817302e205a40bd8279030a054c143814904320994188820c893f000400580090006003c0038013000a004416082cf06e20cbc19b8339002e034c01280d503d6087c01981db03d2035c06c80db03b20b1c19f834d03960dcc1bb838507520d1c10e8223041e0a64135819702b2063c0b1818702da05f40bb8173030205a40c481910526068c14d81b105521274222844107360e841a9833108ae084403a827504f2023c0b2826f010e05bc0a3845f02f204f41db833d030604cc1128207031604a415a825103260ab40898295023a09640d2812704120a7409882a504c6088410682e505be0bbc1758494893b000400480150006003c002801105820b34197835d066e0ce4069802501aa07ac10f803303d2036406d81d9067e0d3402c8081016201bc04780c700ae01d405f845707260e9c1fb8227091a0aec203845f08c60edc212822505620acc15c82ab039a06cc15181d3053a08840d2829503260a2c141821b04320b8c17982f10865126e000800b0006003c17f830106060c640fd81ff01fe091c07c820504720c6c07581f904660374071822a893300040058009002a001c0098303043e00cc202841507560ea41d682270452083c102821d057e091c15c8107038204440dd8257036a049c14f8131034e098c14b8147032a09bc0c6815d030a059c0bd8170892f002400a800700260dc401981d9039607140de82af0386088c15d8405044d) (ReplayFast.packedGroup 6 0x5940b78179093e061413f817b02e2059c0ae826f094e051c106813d06220f3c176825d0432082c24c82d3042e0d5c23c449f8006003c1ae821f09620804255821d031a0a1c0ca8219052e127c0d381c1053e06ec0da44ad8002002c001800f000e004c17f830106320d7406980d503f607fc10f80df01c208c407480d90962080411b84ab01ee087424d84af0756083c1db833d044a081c1288113023a049c098813b028a09b40ad816502de05e40c1818b03260a540d2829d036606e4158849f04320a140ca8297034e0a7c0da84ad0375127e0048015006612bc2028415079a0f441138229057e0ae2257c00100160054001800f000e004c00882ff06020c0c167837107120c64197835d066e0ce400b80d3004a00bc06a81eb03f607fc10f80df01c208c4074803303b607a406c80db03b20cfc0e581c50962080411b84ab01ee126c08381110236049409781390286053411182af036e0a840d484af093e081425180590102027c058806f011e02bc063803f008e0134029805500ae01d403c8097013a02fc250847d094a12a41bd837d091a0844203835308d211ac22f846303ea107419e8427090112be000800b00120054001800f05fe0c0418c832f06ba07ec0ff80df01c208c407484b1040208dc25580f7043a126c08381110236049409783fd079a0f2c10c820d04c212bc0a244b18002002c001800f000e004c002801105fe0c041b88319065e0d7419b8339002e034c01280d503d607ec0ff821f03b607a406b80d901b60cfc1a68309061a0b2c106821909620dcc1bb838507520d1c18d821d0446083c0fc80dd0456038c11980eb01e203dc07e8105021e0464091812d026e097c0a0814304d209ac0ab815902c2058c0b5816d02ea05dc0bf818105020a0c0c8819305260a540d181a505360a740d881b305520aac25a849d08be021c05f808f018e01d405884570736111224ec009002a000c0078011065e0d7419b8339002e034c06a81eb03b6036c1a684070662110402c849d00de0ff402b848c896b034c06a821f01b20edc19e8225040e12b412781b502220a7c08d81a7024a0a5c097819504c20a140a2818304da05e40ad816f02c912c6000800b0006003c003801300220bfc1808303059e0c6419b8339002e034c06a81eb001a07ec0ff80df01c208c407480ef01ea076c06c80db067e0d341028245020a043c08c8123025a097c0a184b1088a11041cd836906a60c54198821103f2037411580e3046603ac07880f7048e041c088811b024a04bc1308145029e09d40b2816f02f2060c1428195096a08741c38381087a00fc048806f015e017c05284a108ad12d6000800b0006003c003801300220b04161837106320cdc19c80d3004a0354006821f006607a406c81d9067e072c0e28297034e0a7c0da81bb095a08941db845f00c601bc01f843d0756088c15782ad036e070c15081c90352073414c81cf051e086c16c82db085912b60048015000e004c1b8803303b2072c15a82b3055a072415d8223057e101420a822707a608a2258c00b002a000c007800700260044167837107120cbc1ae83370672005c0698025005e03540f5821f0066076c0f480d701b2036c0ec833f069a072c0e280590102027c058806f011e02bc063803f008e014c02b807100ea01dc03c8093012e027405f80c5094212c411182af036e0a840d484a5091a101c22f8463076e0ca419e8427044a115c10382b507360e7c1cb824f055a087423e8111036a0df408d829f024a069c097829704c206540a28285029e060c0bc816f02ca09d4108846b03ea1202252c00100160054001800f000e004c00882ff06020b3c1c48319066e0ce4069802501aa07ac0fd81ff03d2035c06c80db067e0d341fb845707020ca423e846106f60dfc1a1842303f211c406e83530456084407184a50466091c07580f701e112c60058009002a000c007800700260c6406980d5001a087c01980d903b20fc4202841507560eb41f6820f087a087413584b1076e0cf41128207049e044408d8125025e09840a2826d02b605940b7817903060a140ca8297034e0a7c0da81bb0566072415d82bf044e0f4c11444b18002004416082c3066e0ce406980250062035410f803303d203640ec833f08c207dc258816502de05e40c18285032a0a5c0d3829f036a06ec0e084ad092e089c0db82bb05720a8415981cd035208940e7829908360a3c10d82d905b610b2256c009002a087c01983d305ee08a415f81c9038612b40de8299036e0a840d444b38002000c007800700260044161838906320ce400b801b01a600a401780d503d600340ed81df01b2036c19f834d064e114c22b845903ea0e9c1ce8397088e07bc23b841d09220db424144b18002002c001800f00220b0c16783190672005c00d80d301aa07ac00681db03be036406d833f069a056c13a826d042205141a98261025e049408d8111049e081c19384530746115c22c8451077e0e5c223834b09220db423444ad80020b04161821f032a0a3c14b81a7053e06d40dd81c10566071c11282bd0836073c10d82d9085912be000800b000e004c1818371043e00cc0ec81cb038a088c15781b7054206a414c8197050e06140bd817102ce05740a9814904ca04cc094811f022a12bc10284a3095a02c406380be895f000400580130022)) (q (ReplayFast.packedGroup 4 0xc00780070026004418c83370672005c06980d503d600340ed80db069a12bc1d583a90962128402380a500de02bc02c809108820c5421e44b18002002c00480150006003c003801300220bfc180830306320cbc19b833901a6009401880d503f607fc10f80df01c208c4074803303d2036419f84b1040208dc25580f7043a126c25783f1080a10541d583a907de0fb41078205095a125c1e983cb0452083415f81c9038606f40db82a103520a6425181970102027c058849f011e02bc063818500e201d403b807b0126027405f80c502f611840b881f702ce12cc0ae820704de09440a3811304c604740988126892f00040058009002a000c00780070026004417f830106060b3c18c832f06ba0cdc19c80d30046009401880d503d600340fd81ff043e037c070823101d207a406c80db067e12c41008237095603dc10e849b020e044408d8125025e04e40a1814d095e0fc41f98405082a0eac1d483ef07da083c102826b02b2058c0b68177030206240c8829303460a6c0d884ad092e06dc15081a90532128c0cb80590102027c058806f011e02bc063803f009a0144029805500ae01c403a807700f201ec0498097013a02fc062843d0952117c230821103ce0d941a0833303ee0d4c259820704a2044c08e8127026204ec0a2826d02b6) (ReplayFast.packedGroup 0 0x16)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x40000000002000040009002040001000490000020040000010002010260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000000002000040009002040001000490000020040000010002010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x589)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x2020220 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3836f0025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x880000000000000000000000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xcbc1ae8391075e0e3c1c680d301aa07ec0ff8205041e087411180df01c208c407480ef01ea0914082810f0232048c09680d90932060c0bc816f02ca056c1368145027604c4093811d0226042412480f9093a0804184830d041a086412f8261028604bc135812502b2046c0b1811102da093c0bb820703020cf414184a30326089414a82b1034a0aa40d881aa893300040058003001e001c0098303065e0d741c7838d040a083c24d818502f605c40b3815d04de051c24c8285041a0864131830d02620804093811d0226042424e824901f1128e000800b0006003c003801305fe0c041818319065e0e3c1c681fb03fe081410780df01c208c407480ef01ea0914082810f0232048c096815b04da051409d8131024e04740898109049203e424e82010612083412f84a304d6050a251c00100160054001800f000e004c00882ff06020c0c16282cf06320e3c1c683e707ca005c06980d503d607ec0ff8205041e037c070823101d203bc07a824503b6036406d833f02b609d41368211028a0984097812502360444083824f048e081c07b8327077e03c422980eb010a08cc047822d00ea07f41a684568943000400580150006003c003801300220bfc1808303058a0dc418c8391075e0e3c1c683e707ca005c069802501aa07ac0fd81ff040a083c10e822301be038411880e901de03d412281db03d2035c06c80db067e093c1288111048e046c07b812501e204bc075826104660514116826d03fa056c1a6836902ca11140b78081016205e404780c7030601d405f828508ae0654194829708c2069c20d81ad044a06cc15982aa893f00040058003001e001c009801105fe0c0418182c506320e340fd81ff040a037c19d8339040e07f4128822d048e08cc07b80f101d51276000800b002a000c00780070026004417f830106060b1418c838d07ce0f9400b80d301aa07ac0fd81ff040a037c070823101d2076c06c80db067e08dc11c80f701d6091c119825101c608b4103822b03fa0c9c06e834d066e07e422b831500ea110404780808937002400a8003001e001c009837106ba0e441d78403082608741118033031a065414b81a7035a06cc15581c10936089c1e983cd0452086415f82870392065c0e18299055a06a40da81ae8937002400a8003001e001c009837106ba0e441d78413043a088c01981d905760ae40e182bf055a08a40da83d1035e08640d482870532065a24cc009002a000c007800700260dc41ae8391075e100c209821d044600cc18883cb079e08641138229050a0afc0ca82b9052e07040d382ab036606b224bc009002a100c20981cd057a0ae411483d3044d) (ReplayFast.packedGroup 4 0x3ac07880f7048e041c088811b024a04bc130814504da09dc10883bf08a60214066808f01a201d4064845706a20d3c23783b90776085410d82dd05b210b2254c00100160054009801105fe0b141f383e5002e034c06a81eb03f6037c0ed80d901b60cfc24f80e3045a08ac0fe80dd069a0cdc0fc8457062a01d4220808f0101129e000800b002a000c00780070026004417f830106060b141678319065e0e3c1c683e707ca005c06980d503d607ec0ff8205041e037c070823101d203bc07a8245020a043c08c8123025a076c06c80db067e127c251820d04be050c135815b04ea09b4108814504c204bc092811b0222041c1278247040e03dc19380f101d608cc11681fd069a0cdc1a98457088a01d40478080894b002400a8403082600cc0ec81c905760afc11383d30451128e00480150806104c019849907960f3c1138229057e0ae224cc00700260dc41c883af043a088c24f81c109320aac0ca81b3052e06b40d3449f8002002c001800f000e004c00882ff06020c0c1628319065e0e3c1c681fb03fe081410780df093606140bd817102ce05741378147027a04cc094811f022a0cec19c849f040e07f40898253045a04741248233024e03e407581310472098c100830904191266000800b0006003c003801305fe0c0418183710632)) (q (ReplayFast.packedGroup 3 0x80418682cb043212940e182ad036a06bc0d48299094e05940b7817903060a1414784a9040e094412380f701e203ac119822d03fa0cdc250821b05b60b6421644a98002002c00a8003001e001c009800500220c0418182c105860b3c1b88319065e0d741c883af071e0e341f383e5002e034c06a81eb03fe0814107821d0446076c06b80d901b60cfc24d818502f605c40b3815d04de051c24f8499038e125c0e784a3041a098c0988127023a044c084824901f21274100830d0596086425281c3055a06d40d781a90532129c0b2816f02f209f40c18285032a0a3c14b81a7035a06cc15582b3044a0edc19384a90466) (ReplayFast.packedGroup 2 0x800b0006003c0038013000a0bfc180830305820b0c162837106320cbc1ae8391075e0e3c1c680d301aa07ec0ff8205041e087411180df01ae126c0c2817b02e2059c0ae826f028e127c24c81c7092e073c251820d04c604c4093811d0226042412480f9093a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x80000000002000040009000040001000090000020040000010002000260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000002000040009000040001000090000020040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3836f0025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x880000000000000000000000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18317001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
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
      exact peel_all [31,159] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b15,b79]) rfl
    ·
      have b15 : plus l z d 15 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 14 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
      by_cases h_117 : (∃ i,(z i).2.val=52 ∧ (z i).1≠(z 0).1)
      ·
        have b117 : plus l z d 117 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 117 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 52 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_117)
        by_cases h_53 : (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1)
        ·
          have b53 : plus l z d 53 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 53 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 52 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_53)
          exact peel_all [103,107] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b51,b53]) rfl
        ·
          have b53 : plus l z d 53 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 53 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 52 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_53) (eq.mp a))
          exact peel_all [5,6,9,25,40,66,77,100,103,120,138,156,159,174,193,235] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b50,b51,b60,b69,b78,b79,b87,b96,b117]) rfl
      ·
        have b117 : plus l z d 117 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 117 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 52 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_117) (eq.mp a))
        by_cases h_53 : (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1)
        ·
          have b53 : plus l z d 53 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 53 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 52 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_53)
          exact peel_all [103,107] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b51,b53]) rfl
        ·
          have b53 : plus l z d 53 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 53 = true ↔ (∃ i,(z i).2.val=52 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 52 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_53) (eq.mp a))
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
              exact peel_all [5,9,17,25] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,25,40,66,77,100,103,106,120,138,145,156,159,174,193,234] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b20,b33,b38,b50,b51,b53,b60,b69,b72,b78,b79,b87,b96,b117]) rfl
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
              exact peel_all [5,9,17,25] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,6,9,16,25,40,66,77,100,103,106,120,138,144,156,159,174,193,234] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b20,b33,b38,b50,b51,b53,b60,b69,b72,b78,b79,b87,b96,b117]) rfl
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
      exact peel_all [5,6,9,25,31,40,66,77,100,103,120,138,156,158,174,193] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b33,b38,b50,b51,b60,b69,b78,b79,b87,b96]) rfl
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
          exact peel_all [5,6,9,25,30,40,66,77,100,103,120,138,156,158,174,187,193] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b33,b38,b50,b51,b60,b69,b78,b79,b87,b93,b96]) rfl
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
          exact peel_all [5,6,9,25,30,40,59,66,100,103,120,138,156,158,174,186,193] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b29,b33,b50,b51,b60,b69,b78,b79,b87,b93,b96]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          exact peel_all [5,6,9,25,30,40,58,66,77,100,103,120,138,156,158,174,186,193] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b29,b33,b38,b50,b51,b60,b69,b78,b79,b87,b93,b96]) rfl
