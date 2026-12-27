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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 95111849812011)) (.fork (leaf 56892171) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 4489665) (leaf 134705812644067)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4407711) (leaf 118211393151111)) (leaf 45501833335)) (.fork (.fork (leaf 54532587) (leaf 141302345244833)) (leaf 53332689936415)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 105015105871919)) (.fork (leaf 58384685) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 5014110) (leaf 138004481728683)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4440493) (leaf 125909316427875)) (leaf 440421933773)) (.fork (.fork (leaf 55646835) (leaf 871577492225609515379708264480)) (leaf 69825498701903))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 16 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 97318390046765)) (.fork (leaf 57645927) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 4522465) (leaf 136905775308983)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4424097) (leaf 123709622460617)) (leaf 51944013910)) (.fork (.fork (leaf 55089711) (leaf 698225385127853240133640929290)) (leaf 67624059232283)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 109411541508227)) (leaf 40669405231)) (.fork (.fork (leaf 53762445) (leaf 139105066770555)) (leaf 43433863667727))) (.fork (.fork (.fork (leaf 4473219) (leaf 132505178546321)) (leaf 452368769771)) (.fork (.fork (leaf 56302275) (leaf 990414902064831194602836918288)) (leaf 85216110813211))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨⟨(monoC true 20 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 96216999387271)) (.fork (leaf 57252663) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4497955) (leaf 136904298930389)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4407775) (leaf 121509793341517)) (leaf 48453926946)) (.fork (.fork (leaf 54860307) (leaf 141304224768237)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 106115288719541)) (.fork (leaf 58384765) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 53188935) (leaf 139103322218701)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 4440573) (leaf 130303738880045)) (leaf 443643552467)) (.fork (.fork (leaf 55974555) (leaf 911196409186092210184164016208)) (leaf 70927023743073))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 101716972740661)) (.fork (leaf 58039191) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 4538849) (leaf 138001260109979)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4424165) (leaf 124806583574659)) (leaf 54494462076)) (.fork (.fork (leaf 55417431) (leaf 822053844696854088489839919116)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4342045) (leaf 114912455614661)) (leaf 42817151055)) (.fork (.fork (leaf 54155709) (leaf 140204577906811)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4473335) (leaf 133605897822307)) (leaf 455724622579)) (.fork (.fork (leaf 56531679) (leaf 1030033818471898054197563752480)) (leaf 88520417992845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 95119231787051)) (.fork (leaf 57072417) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4489711) (leaf 136902151184565)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4407735) (leaf 120406925860891)) (leaf 47245819920)) (.fork (.fork (leaf 54696447) (leaf 141303956250817)) (leaf 57731273482279)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 105015105904807)) (.fork (leaf 58384725) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 5218508) (leaf 138005018534011)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4440533) (leaf 129207851311203)) (leaf 442032743119)) (.fork (.fork (leaf 55810695) (leaf 911196408632676376074215096368)) (leaf 69826572574823))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 99517413531813)) (.fork (leaf 57842559) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4538769) (leaf 137997233119291)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4424129) (leaf 124802288115811)) (leaf 53286355050)) (.fork (.fork (leaf 55253571) (leaf 742796666782183246296282071052)) (leaf 67626341195803)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 113811198697607)) (leaf 42280214599)) (.fork (.fork (leaf 53959077) (leaf 140200686117039)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4473289) (leaf 132506789388457)) (leaf 452905706219)) (.fork (.fork (leaf 56367819) (leaf 1005262323854377006304043515926)) (leaf 85218258542619))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 8 (by decide +kernel))⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 96218610196615)) (.fork (leaf 57449295) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 4506065) (leaf 136905372803241)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407803) (leaf 123709085524113)) (leaf 50601672770)) (.fork (.fork (leaf 55024167) (leaf 141304358969537)) (leaf 65427854778423)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 107211444477955)) (.fork (leaf 39058595863) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 53565813) (leaf 139104664330421)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4456897) (leaf 130307497500845)) (leaf 445254361817)) (.fork (.fork (leaf 56138415) (leaf 955748349207967563039883952259)) (leaf 72019286728707))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 103915459813421)) (.fork (leaf 58383297) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 4555249) (leaf 138003542139035)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4424193) (leaf 125906229502117)) (leaf 435992208065)) (.fork (.fork (leaf 55581291) (leaf 841863303177095435342177665044)) (leaf 69823216672799)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 114912858316945)) (leaf 43756789853)) (.fork (.fork (leaf 54352341) (leaf 140204578857083)) (leaf 53332287332377))) (.fork (.fork (.fork (leaf 4489627) (leaf 134702322065461)) (leaf 457335431929)) (.fork (.fork (leaf 56711925) (leaf 1049843277800734667185862017064)) (leaf 89620063739907))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 16 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 95115071037483)) (.fork (leaf 56924943) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 4489697) (leaf 135801968418967)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4407727) (leaf 119311039013061)) (leaf 46574649350)) (.fork (.fork (leaf 54663675) (leaf 141303419363565)) (leaf 53332690001999)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 105015105904687)) (.fork (leaf 58384717) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 5021748) (leaf 138004750229731)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4440517) (leaf 127008827564131)) (leaf 440690401997)) (.fork (.fork (leaf 55777923) (leaf 871577492225609516479488327712)) (leaf 69826438291503))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 98416693764227)) (.fork (leaf 57809787) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 4530727) (leaf 137997098901563)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4424109) (leaf 123710025212113)) (leaf 52615184480)) (.fork (.fork (leaf 55220799) (leaf 708149458509379421723259224078)) (leaf 67626072694811)))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 112711552868493)) (leaf 41743278143)) (.fork (.fork (leaf 53926305) (leaf 139105067163771)) (leaf 47832447000599))) (.fork (.fork (.fork (leaf 4473257) (leaf 132506252353737)) (leaf 452637237995)) (.fork (.fork (leaf 56335047) (leaf 990414902064898750246649135120)) (leaf 85218258296859))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 96217938927759)) (.fork (leaf 57285435) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 4506001) (leaf 136904835899561)) (leaf 465926415121))) (.fork (.fork (.fork (leaf 4407791) (leaf 123708011454609)) (leaf 49796268086)) (.fork (.fork (leaf 54893079) (leaf 141304358772929)) (leaf 62129856897071)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 106115691307167)) (.fork (leaf 58399683) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 53385567) (leaf 139104127393965)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 4456865) (leaf 130305886822477)) (leaf 444985893593)) (.fork (.fork (leaf 56007327) (leaf 940910596906454227163330347068)) (leaf 70927023825015))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 102814740275227)) (.fork (leaf 58203051) (leaf 1183547452611514839356069757022))) (.fork (.fork (leaf 4555201) (leaf 138003407790235)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4424177) (leaf 124807926014083)) (leaf 434381398715)) (.fork (.fork (leaf 55450203) (leaf 822053845287203943693542785036)) (leaf 68727329169461)))) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 114912724066449)) (leaf 43219853397)) (.fork (.fork (leaf 54319569) (leaf 140204578660475)) (leaf 53330676293657))) (.fork (.fork (.fork (leaf 4489613) (leaf 133606032564323)) (leaf 457066963705)) (.fork (.fork (leaf 56679153) (leaf 1049828770395719859609753681960)) (leaf 88521357615255))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 95119232770093)) (.fork (leaf 57105189) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4489725) (leaf 136903762043081)) (leaf 464449839883))) (.fork (.fork (.fork (leaf 4407759) (leaf 120407194820635)) (leaf 48051224604)) (.fork (.fork (leaf 54729219) (leaf 141304224555201)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 106114751783085)) (.fork (leaf 58384737) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 52822711) (leaf 138005152948451)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4440549) (leaf 129207986053219)) (leaf 443375084243)) (.fork (.fork (leaf 55941783) (leaf 911196409186092210183895384112)) (leaf 69826975162455))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 100617059360903)) (.fork (leaf 58006419) (leaf 1148880900271092483464258256976))) (.fork (.fork (leaf 4538785) (leaf 137997233135739)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4424157) (leaf 124805778268291)) (leaf 53823291506)) (.fork (.fork (leaf 55384659) (leaf 767577834835439091427274178582)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 113812943986823)) (leaf 42682916941)) (.fork (.fork (leaf 54122937) (leaf 140204444672183)) (leaf 51129505521691))) (.fork (.fork (.fork (leaf 4473317) (leaf 132507057627309)) (leaf 455456154355)) (.fork (.fork (leaf 56498907) (leaf 1015176725534081272640691126410)) (leaf 87421576536091))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 96218744414255)) (.fork (leaf 57613155) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 4522419) (leaf 136905641074869)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 4424081) (leaf 123709085556937)) (leaf 51407077454)) (.fork (.fork (leaf 55056939) (leaf 141304358985967)) (leaf 67623924883483)))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 107213323526147)) (.fork (leaf 39729766433) (leaf 2431034422976244434814670925645829369170640906))) (.fork (.fork (leaf 53598585) (leaf 139104933028021)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4456961) (leaf 131403384938543)) (leaf 451026428647)) (.fork (.fork (leaf 56171187) (leaf 980510172086854270676569718796)) (leaf 80823165411331))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 105014166282395)) (.fork (leaf 58384669) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4563499) (leaf 138004481400955)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4440461) (leaf 125908377215173)) (leaf 437468783299)) (.fork (.fork (leaf 55614063) (leaf 846815668756404478836625424406)) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 118208171532423)) (leaf 44562194537)) (.fork (.fork (leaf 54499815) (leaf 140204713140347)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4489645) (leaf 134705544077493)) (leaf 460154348287)) (.fork (.fork (leaf 56859399) (leaf 1064685864255900868649226977326)) (leaf 91819355463811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨⟨(monoC true 23 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 95111849844781)) (.fork (leaf 56908557) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 4489679) (leaf 135801968320663)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4407719) (leaf 118211393167559)) (leaf 46173003905)) (.fork (.fork (leaf 54548973) (leaf 141303419347153)) (leaf 53332690001951)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 105015105872015)) (.fork (leaf 58384695) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 5014111) (leaf 138004616012003)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4440501) (leaf 125909316690019)) (leaf 440556167885)) (.fork (.fork (leaf 55761537) (leaf 871577492225609516479219892256)) (leaf 69825498701911))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 97318390292525)) (.fork (leaf 57662313) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 4522489) (leaf 136905775325399)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4424105) (leaf 123709622493385)) (leaf 52212482138)) (.fork (.fork (leaf 55204413) (leaf 703197093815532109814848192524)) (leaf 67626072629275)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 109412615250051)) (leaf 41206341687)) (.fork (.fork (leaf 53778831) (leaf 139105067032699)) (leaf 47830836387863))) (.fork (.fork (.fork (leaf 4473223) (leaf 132506252353681)) (leaf 452503003883)) (.fork (.fork (leaf 56318661) (leaf 990414902064898750246514917392)) (leaf 85216110829595))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 96217938911367)) (.fork (leaf 57269049) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 4505987) (leaf 136904835670185)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4407779) (leaf 121510062301261)) (leaf 48856629288)) (.fork (.fork (leaf 54876693) (leaf 141304224768245)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 106115557138605)) (.fork (leaf 58384767) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 53205321) (leaf 139103322218709)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4456849) (leaf 130303739125805)) (leaf 443777786579)) (.fork (.fork (leaf 55990941) (leaf 935920755438411884356153589818)) (leaf 70927023824959))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 102814739554331)) (.fork (leaf 58186665) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 4555177) (leaf 138001528610971)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4424169) (leaf 124807791796355)) (leaf 54628696190)) (.fork (.fork (leaf 55433817) (leaf 822053845287203942044074016780)) (leaf 68726792233005)))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 114912723574861)) (leaf 42951385169)) (.fork (.fork (leaf 54303183) (leaf 140204578398331)) (leaf 53328528793625))) (.fork (.fork (.fork (leaf 4473337) (leaf 133605898084451)) (leaf 455858856691)) (.fork (.fork (leaf 56548065) (leaf 1044890913106860332580175134758)) (leaf 88521357615247))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 95119232573485)) (.fork (leaf 57088803) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4489713) (leaf 136903762026697)) (leaf 464315605771))) (.fork (.fork (.fork (leaf 4407751) (leaf 120406926319643)) (leaf 47380054034)) (.fork (.fork (leaf 54712833) (leaf 141303956283609)) (leaf 57731273482311)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 106113677910161)) (.fork (leaf 58384727) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 5218911) (leaf 138005018599603)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4440541) (leaf 129207851573347)) (leaf 442166977231)) (.fork (.fork (leaf 55827081) (leaf 911196409186092209084383756336)) (leaf 69826975162423))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 99517815234611)) (.fork (leaf 57990033) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 4538779) (leaf 137997233119323)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4424137) (leaf 124805644050563)) (leaf 53689057392)) (.fork (.fork (leaf 55269957) (leaf 767577832769376733023948816406)) (leaf 68723570810925)))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 113811198713999)) (leaf 42548682827)) (.fork (.fork (leaf 53975463) (leaf 140202833862815)) (leaf 48932092846089))) (.fork (.fork (.fork (leaf 4473315) (leaf 132506789388489)) (leaf 455321920243)) (.fork (.fork (leaf 56482521) (leaf 1005271995260933923337441165334)) (leaf 85222151577731))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 96218744217647)) (.fork (leaf 57465681) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4506097) (leaf 136905372803301)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4424077) (leaf 123709085556881)) (leaf 51004375112)) (.fork (.fork (leaf 55040553) (leaf 141304358985951)) (leaf 65427989127267)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 107212249784323)) (.fork (leaf 39192829977) (leaf 1267728283084220674327277469824))) (.fork (.fork (leaf 53582199) (leaf 139104664461493)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4456905) (leaf 130307766132963)) (leaf 445388595929)) (.fork (.fork (leaf 56154801) (leaf 965653078595662189055595044870)) (leaf 72020360470531))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(incC true 9 19 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 103915460059181)) (.fork (leaf 58384665) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 4555259) (leaf 138003676356763)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4432411) (leaf 125907840344261)) (leaf 437334549187)) (.fork (.fork (leaf 55597677) (leaf 841863304062557166928214392852)) (leaf 69823216672815)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 114912858317001)) (leaf 44025258081)) (.fork (.fork (leaf 54483429) (leaf 140204578889967)) (leaf 53332287348761))) (.fork (.fork (.fork (leaf 4489633) (leaf 134702591025205)) (leaf 460020114175)) (.fork (.fork (leaf 56728311) (leaf 1059748007188411278803332268172)) (leaf 91818818592899))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 95118829920301)) (.fork (leaf 57056031) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4489709) (leaf 135804115935383)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4407731) (leaf 119311307415701)) (leaf 46843117578)) (.fork (.fork (leaf 54680061) (leaf 141303956119745)) (leaf 56628540203047)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 105015105904783)) (.fork (leaf 58384719) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 5021876) (leaf 138005018271867)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4440525) (leaf 128108474212521)) (leaf 441898509007)) (.fork (.fork (leaf 55794309) (leaf 871577492225609516479488393248)) (leaf 69826438291535))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 99513654517813)) (.fork (leaf 57826173) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4538755) (leaf 137997098901595)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4424117) (leaf 124801751244899)) (leaf 52883652708)) (.fork (.fork (leaf 55237185) (leaf 713101823203226734181224775696)) (leaf 67626206978075)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 112713163448397)) (leaf 41877512257)) (.fork (.fork (leaf 53942691) (leaf 139105067229307)) (leaf 48929945346057))) (.fork (.fork (.fork (leaf 4473269) (leaf 132506789159081)) (leaf 452771472107)) (.fork (.fork (leaf 56351433) (leaf 1000319630567095617528907464724)) (leaf 85218258313243))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 96218475782191)) (.fork (leaf 57432909) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 4506025) (leaf 136904835899593)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4407799) (leaf 123708011454623)) (leaf 50064736314)) (.fork (.fork (leaf 54909465) (leaf 141304358904001)) (leaf 62129856913511)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 106115691372719)) (.fork (leaf 38118957065) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 53401953) (leaf 139104127590573)) (leaf 31338296188937))) (.fork (.fork (.fork (leaf 4456873) (leaf 130306155323469)) (leaf 445120127705)) (.fork (.fork (leaf 56122029) (leaf 945862961526514563876414799934)) (leaf 72018749857795))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 102815008776219)) (.fork (leaf 58219437) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 4555235) (leaf 138003407855771)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4424189) (leaf 124808731320451)) (leaf 435857973953)) (.fork (.fork (leaf 55466589) (leaf 827006209981051255601953816590)) (leaf 69823216607263)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 114912858284177)) (leaf 43488321625)) (.fork (.fork (leaf 54335955) (leaf 140204578791547)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4489617) (leaf 133606435217507)) (leaf 457201197817)) (.fork (.fork (leaf 56695539) (leaf 1049843277505555235159850156072)) (leaf 89619258433539))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 15 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 96211495673899)) (.fork (leaf 57236277) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 4489729) (leaf 136904298930377)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4407767) (leaf 120409073868827)) (leaf 48185458718)) (.fork (.fork (leaf 54843921) (leaf 141304224751809)) (leaf 62125695688749)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 106115288703145)) (.fork (leaf 58384753) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 53002939) (leaf 139103053717709)) (leaf 13745036271621))) (.fork (.fork (.fork (leaf 4440557) (leaf 130303738617901)) (leaf 443509318355)) (.fork (.fork (leaf 55958169) (leaf 911196409186092210184163819568)) (leaf 70926889525345))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 100617059377319)) (.fork (leaf 58022805) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4538825) (leaf 138001260044443)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4424161) (leaf 124806046703747)) (leaf 54225993848)) (.fork (.fork (leaf 55401045) (leaf 822024830477183337389646970892)) (leaf 68725718556749)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 114909770817677)) (leaf 42686259806)) (.fork (.fork (leaf 54139323) (leaf 140204444672215)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4473321) (leaf 132507191861423)) (leaf 455590388467)) (.fork (.fork (leaf 56515293) (leaf 1025081454921766890906921844766)) (leaf 87421577486363))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 96218744414351)) (.fork (leaf 57629541) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4522433) (leaf 136905641205941)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4424085) (leaf 123709085573265)) (leaf 51809779796)) (.fork (.fork (leaf 55073325) (leaf 693292364427837485998026178580)) (leaf 67623924949019)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 109411004637315)) (leaf 40132468775)) (.fork (.fork (leaf 53746059) (leaf 139105066262651)) (leaf 40133852209157))) (.fork (.fork (.fork (leaf 4465183) (leaf 131405532487823)) (leaf 451160662759)) (.fork (.fork (leaf 56187573) (leaf 990405230067978467210733617168)) (leaf 85214231765019))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 105015105675311)) (.fork (leaf 58384671) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4972590) (leaf 138004481663099)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4440469) (leaf 125908377247941)) (leaf 437603017411)) (.fork (.fork (leaf 55630449) (leaf 871577491081897872010833952800)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 118210990497927)) (leaf 44964896879)) (.fork (.fork (leaf 54516201) (leaf 141300197744801)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4489647) (leaf 134705544192197)) (leaf 460288582399)) (.fork (.fork (leaf 56875785) (leaf 1064700371365736244199323451438)) (leaf 95111044505643))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 14 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 95111849812011)) (.fork (leaf 56892171) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 4489665) (leaf 134705812644067)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4407711) (leaf 118211393151111)) (leaf 45501833335)) (.fork (.fork (leaf 54532587) (leaf 141302345244833)) (leaf 53332689936415)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 105015105871919)) (.fork (leaf 58384685) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 5014110) (leaf 138004481728683)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4440493) (leaf 125909316427875)) (leaf 440421933773)) (.fork (.fork (leaf 55646835) (leaf 871577492225609515379708264480)) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 97318390046765)) (.fork (leaf 57645927) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 4522465) (leaf 136905775308983)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4424097) (leaf 123709622460617)) (leaf 51944013910)) (.fork (.fork (leaf 55089711) (leaf 698225385127853240133640929290)) (leaf 67624059232283)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 109411541508227)) (leaf 40669405231)) (.fork (.fork (leaf 53762445) (leaf 139105066770555)) (leaf 43433863667727))) (.fork (.fork (.fork (leaf 4473219) (leaf 132505178546321)) (leaf 452368769771)) (.fork (.fork (leaf 56302275) (leaf 990414902064831194602836918288)) (leaf 85216110813211)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 96216999387271)) (.fork (leaf 57252663) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4497955) (leaf 136904298930389)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4407775) (leaf 121509793341517)) (leaf 48453926946)) (.fork (.fork (leaf 54860307) (leaf 141304224768237)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 106115288719541)) (.fork (leaf 58384765) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 53188935) (leaf 139103322218701)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 4440573) (leaf 130303738880045)) (leaf 443643552467)) (.fork (.fork (leaf 55974555) (leaf 911196409186092210184164016208)) (leaf 70927023743073))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 101716972740661)) (.fork (leaf 58039191) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 4538849) (leaf 138001260109979)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4424165) (leaf 124806583574659)) (leaf 54494462076)) (.fork (.fork (leaf 55417431) (leaf 822053844696854088489839919116)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4342045) (leaf 114912455614661)) (leaf 42817151055)) (.fork (.fork (leaf 54155709) (leaf 140204577906811)) (leaf 53328528777241))) (.fork (.fork (.fork (leaf 4473335) (leaf 133605897822307)) (leaf 455724622579)) (.fork (.fork (leaf 56531679) (leaf 1030033818471898054197563752480)) (leaf 88520417992845))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 95119231787051)) (.fork (leaf 57072417) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4489711) (leaf 136902151184565)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4407735) (leaf 120406925860891)) (leaf 47245819920)) (.fork (.fork (leaf 54696447) (leaf 141303956250817)) (leaf 57731273482279)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 105015105904807)) (.fork (leaf 58384725) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 5218508) (leaf 138005018534011)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4440533) (leaf 129207851311203)) (leaf 442032743119)) (.fork (.fork (leaf 55810695) (leaf 911196408632676376074215096368)) (leaf 69826572574823))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 99517413531813)) (.fork (leaf 57842559) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4538769) (leaf 137997233119291)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4424129) (leaf 124802288115811)) (leaf 53286355050)) (.fork (.fork (leaf 55253571) (leaf 742796666782183246296282071052)) (leaf 67626341195803)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 113811198697607)) (leaf 42280214599)) (.fork (.fork (leaf 53959077) (leaf 140200686117039)) (leaf 48930482233353))) (.fork (.fork (.fork (leaf 4473289) (leaf 132506789388457)) (leaf 452905706219)) (.fork (.fork (leaf 56367819) (leaf 1005262323854377006304043515926)) (leaf 85218258542619)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 96218610196615)) (.fork (leaf 57449295) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 4506065) (leaf 136905372803241)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407803) (leaf 123709085524113)) (leaf 50601672770)) (.fork (.fork (leaf 55024167) (leaf 141304358969537)) (leaf 65427854778423)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 107211444477955)) (.fork (leaf 39058595863) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 53565813) (leaf 139104664330421)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4456897) (leaf 130307497500845)) (leaf 445254361817)) (.fork (.fork (leaf 56138415) (leaf 955748349207967563039883952259)) (leaf 72019286728707))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 103915459813421)) (.fork (leaf 58383297) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 4555249) (leaf 138003542139035)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4424193) (leaf 125906229502117)) (leaf 435992208065)) (.fork (.fork (leaf 55581291) (leaf 841863303177095435342177665044)) (leaf 69823216672799)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 114912858316945)) (leaf 43756789853)) (.fork (.fork (leaf 54352341) (leaf 140204578857083)) (leaf 53332287332377))) (.fork (.fork (.fork (leaf 4489627) (leaf 134702322065461)) (leaf 457335431929)) (.fork (.fork (leaf 56711925) (leaf 1049843277800734667185862017064)) (leaf 89620063739907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 95115071037483)) (.fork (leaf 56924943) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 4489697) (leaf 135801968418967)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4407727) (leaf 119311039013061)) (leaf 46574649350)) (.fork (.fork (leaf 54663675) (leaf 141303419363565)) (leaf 53332690001999)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 105015105904687)) (.fork (leaf 58384717) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 5021748) (leaf 138004750229731)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4440517) (leaf 127008827564131)) (leaf 440690401997)) (.fork (.fork (leaf 55777923) (leaf 871577492225609516479488327712)) (leaf 69826438291503))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 98416693764227)) (.fork (leaf 57809787) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 4530727) (leaf 137997098901563)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4424109) (leaf 123710025212113)) (leaf 52615184480)) (.fork (.fork (leaf 55220799) (leaf 708149458509379421723259224078)) (leaf 67626072694811)))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 112711552868493)) (leaf 41743278143)) (.fork (.fork (leaf 53926305) (leaf 139105067163771)) (leaf 47832447000599))) (.fork (.fork (.fork (leaf 4473257) (leaf 132506252353737)) (leaf 452637237995)) (.fork (.fork (leaf 56335047) (leaf 990414902064898750246649135120)) (leaf 85218258296859)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 96217938927759)) (.fork (leaf 57285435) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 4506001) (leaf 136904835899561)) (leaf 465926415121))) (.fork (.fork (.fork (leaf 4407791) (leaf 123708011454609)) (leaf 49796268086)) (.fork (.fork (leaf 54893079) (leaf 141304358772929)) (leaf 62129856897071)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 106115691307167)) (.fork (leaf 58399683) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 53385567) (leaf 139104127393965)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 4456865) (leaf 130305886822477)) (leaf 444985893593)) (.fork (.fork (leaf 56007327) (leaf 940910596906454227163330347068)) (leaf 70927023825015))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 102814740275227)) (.fork (leaf 58203051) (leaf 1183547452611514839356069757022))) (.fork (.fork (leaf 4555201) (leaf 138003407790235)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4424177) (leaf 124807926014083)) (leaf 434381398715)) (.fork (.fork (leaf 55450203) (leaf 822053845287203943693542785036)) (leaf 68727329169461)))) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 114912724066449)) (leaf 43219853397)) (.fork (.fork (leaf 54319569) (leaf 140204578660475)) (leaf 53330676293657))) (.fork (.fork (.fork (leaf 4489613) (leaf 133606032564323)) (leaf 457066963705)) (.fork (.fork (leaf 56679153) (leaf 1049828770395719859609753681960)) (leaf 88521357615255))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 95119232770093)) (.fork (leaf 57105189) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4489725) (leaf 136903762043081)) (leaf 464449839883))) (.fork (.fork (.fork (leaf 4407759) (leaf 120407194820635)) (leaf 48051224604)) (.fork (.fork (leaf 54729219) (leaf 141304224555201)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 106114751783085)) (.fork (leaf 58384737) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 52822711) (leaf 138005152948451)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4440549) (leaf 129207986053219)) (leaf 443375084243)) (.fork (.fork (leaf 55941783) (leaf 911196409186092210183895384112)) (leaf 69826975162455))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 100617059360903)) (.fork (leaf 58006419) (leaf 1148880900271092483464258256976))) (.fork (.fork (leaf 4538785) (leaf 137997233135739)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4424157) (leaf 124805778268291)) (leaf 53823291506)) (.fork (.fork (leaf 55384659) (leaf 767577834835439091427274178582)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 113812943986823)) (leaf 42682916941)) (.fork (.fork (leaf 54122937) (leaf 140204444672183)) (leaf 51129505521691))) (.fork (.fork (.fork (leaf 4473317) (leaf 132507057627309)) (leaf 455456154355)) (.fork (.fork (leaf 56498907) (leaf 1015176725534081272640691126410)) (leaf 87421576536091)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 96218744414255)) (.fork (leaf 57613155) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 4522419) (leaf 136905641074869)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 4424081) (leaf 123709085556937)) (leaf 51407077454)) (.fork (.fork (leaf 55056939) (leaf 141304358985967)) (leaf 67623924883483)))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 107213323526147)) (.fork (leaf 39729766433) (leaf 2431034422976244434814670925645829369170640906))) (.fork (.fork (leaf 53598585) (leaf 139104933028021)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4456961) (leaf 131403384938543)) (leaf 451026428647)) (.fork (.fork (leaf 56171187) (leaf 980510172086854270676569718796)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 105014166282395)) (.fork (leaf 58384669) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4563499) (leaf 138004481400955)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4440461) (leaf 125908377215173)) (leaf 437468783299)) (.fork (.fork (leaf 55614063) (leaf 846815668756404478836625424406)) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 118208171532423)) (leaf 44562194537)) (.fork (.fork (leaf 54499815) (leaf 140204713140347)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4489645) (leaf 134705544077493)) (leaf 460154348287)) (.fork (.fork (leaf 56859399) (leaf 1064685864255900868649226977326)) (leaf 91819355463811))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 95111849844781)) (.fork (leaf 56908557) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 4489679) (leaf 135801968320663)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4407719) (leaf 118211393167559)) (leaf 46173003905)) (.fork (.fork (leaf 54548973) (leaf 141303419347153)) (leaf 53332690001951)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 105015105872015)) (.fork (leaf 58384695) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 5014111) (leaf 138004616012003)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4440501) (leaf 125909316690019)) (leaf 440556167885)) (.fork (.fork (leaf 55761537) (leaf 871577492225609516479219892256)) (leaf 69825498701911))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 97318390292525)) (.fork (leaf 57662313) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 4522489) (leaf 136905775325399)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4424105) (leaf 123709622493385)) (leaf 52212482138)) (.fork (.fork (leaf 55204413) (leaf 703197093815532109814848192524)) (leaf 67626072629275)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 109412615250051)) (leaf 41206341687)) (.fork (.fork (leaf 53778831) (leaf 139105067032699)) (leaf 47830836387863))) (.fork (.fork (.fork (leaf 4473223) (leaf 132506252353681)) (leaf 452503003883)) (.fork (.fork (leaf 56318661) (leaf 990414902064898750246514917392)) (leaf 85216110829595)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 96217938911367)) (.fork (leaf 57269049) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 4505987) (leaf 136904835670185)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4407779) (leaf 121510062301261)) (leaf 48856629288)) (.fork (.fork (leaf 54876693) (leaf 141304224768245)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 106115557138605)) (.fork (leaf 58384767) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 53205321) (leaf 139103322218709)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4456849) (leaf 130303739125805)) (leaf 443777786579)) (.fork (.fork (leaf 55990941) (leaf 935920755438411884356153589818)) (leaf 70927023824959))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 102814739554331)) (.fork (leaf 58186665) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 4555177) (leaf 138001528610971)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4424169) (leaf 124807791796355)) (leaf 54628696190)) (.fork (.fork (leaf 55433817) (leaf 822053845287203942044074016780)) (leaf 68726792233005)))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 114912723574861)) (leaf 42951385169)) (.fork (.fork (leaf 54303183) (leaf 140204578398331)) (leaf 53328528793625))) (.fork (.fork (.fork (leaf 4473337) (leaf 133605898084451)) (leaf 455858856691)) (.fork (.fork (leaf 56548065) (leaf 1044890913106860332580175134758)) (leaf 88521357615247))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 95119232573485)) (.fork (leaf 57088803) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4489713) (leaf 136903762026697)) (leaf 464315605771))) (.fork (.fork (.fork (leaf 4407751) (leaf 120406926319643)) (leaf 47380054034)) (.fork (.fork (leaf 54712833) (leaf 141303956283609)) (leaf 57731273482311)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 106113677910161)) (.fork (leaf 58384727) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 5218911) (leaf 138005018599603)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4440541) (leaf 129207851573347)) (leaf 442166977231)) (.fork (.fork (leaf 55827081) (leaf 911196409186092209084383756336)) (leaf 69826975162423))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 99517815234611)) (.fork (leaf 57990033) (leaf 1143928535060736335292688089166))) (.fork (.fork (leaf 4538779) (leaf 137997233119323)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4424137) (leaf 124805644050563)) (leaf 53689057392)) (.fork (.fork (leaf 55269957) (leaf 767577832769376733023948816406)) (leaf 68723570810925)))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 113811198713999)) (leaf 42548682827)) (.fork (.fork (leaf 53975463) (leaf 140202833862815)) (leaf 48932092846089))) (.fork (.fork (.fork (leaf 4473315) (leaf 132506789388489)) (leaf 455321920243)) (.fork (.fork (leaf 56482521) (leaf 1005271995260933923337441165334)) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 96218744217647)) (.fork (leaf 57465681) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4506097) (leaf 136905372803301)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4424077) (leaf 123709085556881)) (leaf 51004375112)) (.fork (.fork (leaf 55040553) (leaf 141304358985951)) (leaf 65427989127267)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 107212249784323)) (.fork (leaf 39192829977) (leaf 1267728283084220674327277469824))) (.fork (.fork (leaf 53582199) (leaf 139104664461493)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4456905) (leaf 130307766132963)) (leaf 445388595929)) (.fork (.fork (leaf 56154801) (leaf 965653078595662189055595044870)) (leaf 72020360470531))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 103915460059181)) (.fork (leaf 58384665) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 4555259) (leaf 138003676356763)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4432411) (leaf 125907840344261)) (leaf 437334549187)) (.fork (.fork (leaf 55597677) (leaf 841863304062557166928214392852)) (leaf 69823216672815)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 114912858317001)) (leaf 44025258081)) (.fork (.fork (leaf 54483429) (leaf 140204578889967)) (leaf 53332287348761))) (.fork (.fork (.fork (leaf 4489633) (leaf 134702591025205)) (leaf 460020114175)) (.fork (.fork (leaf 56728311) (leaf 1059748007188411278803332268172)) (leaf 91818818592899)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 95118829920301)) (.fork (leaf 57056031) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4489709) (leaf 135804115935383)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4407731) (leaf 119311307415701)) (leaf 46843117578)) (.fork (.fork (leaf 54680061) (leaf 141303956119745)) (leaf 56628540203047)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 105015105904783)) (.fork (leaf 58384719) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 5021876) (leaf 138005018271867)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4440525) (leaf 128108474212521)) (leaf 441898509007)) (.fork (.fork (leaf 55794309) (leaf 871577492225609516479488393248)) (leaf 69826438291535))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 99513654517813)) (.fork (leaf 57826173) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4538755) (leaf 137997098901595)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4424117) (leaf 124801751244899)) (leaf 52883652708)) (.fork (.fork (leaf 55237185) (leaf 713101823203226734181224775696)) (leaf 67626206978075)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 112713163448397)) (leaf 41877512257)) (.fork (.fork (leaf 53942691) (leaf 139105067229307)) (leaf 48929945346057))) (.fork (.fork (.fork (leaf 4473269) (leaf 132506789159081)) (leaf 452771472107)) (.fork (.fork (leaf 56351433) (leaf 1000319630567095617528907464724)) (leaf 85218258313243)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 96218475782191)) (.fork (leaf 57432909) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 4506025) (leaf 136904835899593)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4407799) (leaf 123708011454623)) (leaf 50064736314)) (.fork (.fork (leaf 54909465) (leaf 141304358904001)) (leaf 62129856913511)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 106115691372719)) (.fork (leaf 38118957065) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 53401953) (leaf 139104127590573)) (leaf 31338296188937))) (.fork (.fork (.fork (leaf 4456873) (leaf 130306155323469)) (leaf 445120127705)) (.fork (.fork (leaf 56122029) (leaf 945862961526514563876414799934)) (leaf 72018749857795))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 102815008776219)) (.fork (leaf 58219437) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 4555235) (leaf 138003407855771)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4424189) (leaf 124808731320451)) (leaf 435857973953)) (.fork (.fork (leaf 55466589) (leaf 827006209981051255601953816590)) (leaf 69823216607263)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 114912858284177)) (leaf 43488321625)) (.fork (.fork (leaf 54335955) (leaf 140204578791547)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4489617) (leaf 133606435217507)) (leaf 457201197817)) (.fork (.fork (leaf 56695539) (leaf 1049843277505555235159850156072)) (leaf 89619258433539))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 96211495673899)) (.fork (leaf 57236277) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 4489729) (leaf 136904298930377)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4407767) (leaf 120409073868827)) (leaf 48185458718)) (.fork (.fork (leaf 54843921) (leaf 141304224751809)) (leaf 62125695688749)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 106115288703145)) (.fork (leaf 58384753) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 53002939) (leaf 139103053717709)) (leaf 13745036271621))) (.fork (.fork (.fork (leaf 4440557) (leaf 130303738617901)) (leaf 443509318355)) (.fork (.fork (leaf 55958169) (leaf 911196409186092210184163819568)) (leaf 70926889525345))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 100617059377319)) (.fork (leaf 58022805) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4538825) (leaf 138001260044443)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4424161) (leaf 124806046703747)) (leaf 54225993848)) (.fork (.fork (leaf 55401045) (leaf 822024830477183337389646970892)) (leaf 68725718556749)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 114909770817677)) (leaf 42686259806)) (.fork (.fork (leaf 54139323) (leaf 140204444672215)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4473321) (leaf 132507191861423)) (leaf 455590388467)) (.fork (.fork (leaf 56515293) (leaf 1025081454921766890906921844766)) (leaf 87421577486363)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 96218744414351)) (.fork (leaf 57629541) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4522433) (leaf 136905641205941)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4424085) (leaf 123709085573265)) (leaf 51809779796)) (.fork (.fork (leaf 55073325) (leaf 693292364427837485998026178580)) (leaf 67623924949019)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 109411004637315)) (leaf 40132468775)) (.fork (.fork (leaf 53746059) (leaf 139105066262651)) (leaf 40133852209157))) (.fork (.fork (.fork (leaf 4465183) (leaf 131405532487823)) (leaf 451160662759)) (.fork (.fork (leaf 56187573) (leaf 990405230067978467210733617168)) (leaf 85214231765019))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 105015105675311)) (.fork (leaf 58384671) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4972590) (leaf 138004481663099)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4440469) (leaf 125908377247941)) (leaf 437603017411)) (.fork (.fork (leaf 55630449) (leaf 871577491081897872010833952800)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 118210990497927)) (leaf 44964896879)) (.fork (.fork (leaf 54516201) (leaf 141300197744801)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4489647) (leaf 134705544192197)) (leaf 460288582399)) (.fork (.fork (leaf 56875785) (leaf 1064700371365736244199323451438)) (leaf 95111044505643))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0xc00783d905220b2416582d102c605dc0ae817f057e06241458193086a067417282968cdb000400580150006003c00883d707b2113400b801b003a009414382890522053c15b825704b6099c337814708a60f7422c828b05320af40ad816102ce0b3c0ba817d030e06440cd866d052e14cc21b828f05920b4416c82930852113c20c85f501ca044407d81010c2e18442c0825d0be119b6000800f00220d2c1a6835f089a005c00e802505220a8c12b82670cde051c22982e305ca06c40ce82ef0326071c17b818903a20a6c0bf81db05fa05dc16b81e505a20a4c0f78307059210a42278419061e0a3c2fa831908aa104c07281110202184424b825d07ea0a94336837d00c2168c03380568cd300040058009002a000c007801107ae0f641af844d002e0094143828905220a8c159814f056e05540ac825704ce19bc0a38453058219a4168817702fe06240c9819d034e19ac0d88221043608543338203062207c40f381dd03a6072432f81b303520b940cf8195031606040bc82d905a60a4c0b58429089e0b140ae86610cc60a6415c82ef056a071c17b814d03a20a6c14281db05fa0f7420c81e5051617d40f78307057a0394187815b02220c64161810105960a3c22a84370826184414b83f50a4a19b4332824d068d19be0a181408cdb00442268017003a009401e825704ce114c214844f0bea028c07280bb022201ec08085db0c2e1844236847f0506125c12e829d05420a941c2837b06ee170a335c009002a001c00984a709520a8c159803f069208d411782290446089c19b822d055a0d0c2b3854709e613d427b82b105320a9c154852506560a5c10a82e5064606cc10182f1062207240f881d303ce0772334c0010016000c00783d707b20a1c144814f056e05a416482c3051e056c1f782bd0515199e0038013094e082c1918213054e0ca426682a88ccb000400583d707b20a1c14482910546053c15b8233045a089c1108665040207e418781f103de079c0f281dd03b6074c0e881c9038e197c0d981a9033e06540c5818102f20b4c0b582c502ba1984331829905720bbc15a81b1029a069c142819d07ba064c1458189057a05fc0ad817705860b440b44665800e004c25384a90412084410b821d0cca0ab427a84f7054e0aa41908329042519960048015000e004c25383350666087c115832706820aa42b282b08cc700040058003001e0f640ab82bf02b60a2c16183ef05960a3a330c00100160f5c1ec82870512116422d82850516053415f82b90569197e15181bd05e2071c14c81d10cbe076c10081e5061e07ba32fc0070026129c26184cb054e0aa419083290425) (q (ReplayFast.packedGroup 4 0xbbc10d81c7042a074433381db0406079418881ef03e20c3c0f3820103ba08240e982110392197c0d981a905ca067c14b81950a66151c29e818b055a0aa40c0832705b2087c14983350852113c20c833d0bea0abc072811101f6040430b86110b0e09742f846618002002c001800f07b20a44151866907c60f7c146815702b60b0c0b482d102ee05fc0c48193033a19ac110821b042a199c101831103e2079c0ee81d30392197c0d981a905ca067c14b8195086a062c1458181057e05e40ae82d302d60b12334c0010016002400a8003001e001c009800507ae0f6425384a9050e0a2414882a3056600fc1a48235045e08a4111866f028a19a414683e106b6198411083370cd60ab40ce854709e613d427b8193052e0a6415382a903120cac0bf821502ee083419182d1040a080c0b483130622058c0f981f102ba07a40f381df03ba07540e981cb03920bcc17881b503660b9c0cf8195031606043368285029a0ad415c8157057e056c145816107de0b2414746618002002c001800f07ae0f64143828905220a8c10d82150cce080c18881f103ce07740e981c90cbe06cc0d4819f032a062c0c0817905a619b4142814d056a0ae40ab815b02c2198414783ef086e0a2c14b82bf05ca05740ce8163032605a40c482d102fe05da330c0010016) (ReplayFast.packedGroup 2 0x10016002400a8003001e001c009801107ae0f6425384a9089a005c00d801d004a0a1c144829105460acc0a782b7007e095c12d8267069208d4337814708a619a41f183ed07be0a3433082b9056a053414283dd08b20a2c14c82bd02b60b0c0b482d102ee05fc0c48193033a069c33581b10442)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4000000004000002000080041001040041000090040020040000010402010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000004000002000080041001040041000090040020040000010402010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x69d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x2020220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xd741af844d002e006c012800d04ae096c1338665028e114c04f80a7015202ac058860b0c2e179c2c4850b097a0aac32086230722135c2da46718016001c0098011098a113400b8025007a003412b82670cca051c22984290ce217d42fc84190bb201e409380bb027a02a405c81370c22185c31f849505061454274865a8ce30004005800700260014008834b06ba13142268025007200f400682a3056600fc1338349046a19940a384530146035c07281330176037c088813d00f202140498095017e030c080810f025e176431f86110c2e104420c84950506181c2fe827f04c2052c1368671055e196c19e833b09de0cd41198343043e0d1c1588327048a0ecc108820904020c5c18782a503de0ec40f285b505f60ddc14e46718002001c009800500220d341af84c50036003415182b304b6197c332814708a6147c2c485150c16191c2f3867105360bd40e881db03ca07bc1878201063208241528211064e087c1978335055608b41c98391071e08cc2e7824f068d19c61af801704ae11b423b850b0c4919e6000800b002a003c003801300220d741af84a9089a005c012800d05460acc01f825704ce0d2411a865f04060c440f881e703ba074c332814708a619dc0ac866f036606a40cf81950316060433c867103620a4c0dd8429089e071433a81cf03b2078c0f6830d03fe19f414c82ef038e0bdc0e8829b03b607940f7830f040219cc1f584250cfe17e405180d701ca04cc05d80df022204f404980990182030c0628101025e182c30886170a9a19ec1568543099a15042fd82a708ca11bc19082130432087c19a833d055e14742c586190c4519fe0038013094e12a4159803f069208d42638513054e0abc190833d0426089c10c8221043e0ca419a82a909ee0ab2339c00b001e003433b81590bda01fc07c80bb0222028c07086730bb119f6000800b002a003c00380130022113401282b3007e099c1a482350cca051c22984cb09e6116c33085ed067a01fc09582af017604f4054813b0c2e163c32b466f800e004c25384a905460acc01f8349046a08bc32f8203062207c40f381dd03a607240de82f1038e0a640e884c3099613cc0ed82a705520ab40f2833703de088418783290402084c19046778002002c1eb83d9050e053c0a881550576054c14582b507ba053414246718522057c3348671059d19d6000800b0012005400780070026001400883d706960d341ae835f0952005c0168031001a0a1c14882a3056600fc12b8349046a197c101831103e2079c0ee81d3039219940a2814708a619d41f5842508b60f7414c828505e205340d982b50352054c0cf8155032a05640c5815f0cd20604167867102ea0a4c0be8429030e06440cd867903620bbc0e382f703a20a6c0ed81e5060607bc18782010cee0524137813f088219bc05180d7026602ec06f813d0126026406180c5025e182c2a684f9055a19ec2b284cd054e0c841098219043e0cd4116833d04660d0c15783470562144c28e824504920ecc14f8619075e16d42dd827304ee188a33dc015000e004c2628665028e18fc2ad86568cef0054003801300221314226801704ae19940a3845308ca11d433b80a301ae039405d80df0222024c06080c301ee182c2f0854d088e17ec2a184d90c7d19de008844d002e095c2fc866f0892110c33b46798006003c14881a705c6067414b819307c20f8c0c4828d051e05fc160817705a20b2233bc015000e004c008835f094e113400b82a3056600fc12b8349046a197c101831103e2079c0ee81d30cca051c22981c705ee074414d81db08ea131c28981e50bc20a9c15781ef01a60cf418780df044e08040608221064217ec109854306520aa233ac001001600540078007002600441eb83d9094e12a4226800d050e0a4415182b3029e054401f8349046a08bc332814708a60a2c2f682bb00fe03e409581590176044409e815f0cd2028c05280e102760b3c33985d90986132c27982a705520ab432b833704420ca4109832104020c3c0f781e503b607440e381bd036606a40cf8195031606043388293085219bc2208449027e09bc0a484650aaa17ea339c00100160a8c32f8203062207c40f381dd03a6072422c829905e206cc0d4819f032a062c0c086710526106433746718006003c14882d905ae0b440bf818903260674172829707c20f8c146828f05920b02337c011089a005c12b8665028e10a42fa466d8002002400a800f000e004c002801106960d7425384a9089a0094159803f04ce0d2411a822f0cca051c22985610a8e14f429782ad05520cdc1938221043e0cbc1948335042608b419e832104660d0c15782a7068e0ac428f8517048a0ecc33582a5076216d41c8837705560a742c484ef0c2e181c05480bb010919ae008844d004a099c332814708a6161c28786170ca2040408880f28cd3000c0078167058e0b0414783df0519199e001800f02c20b0c164828d07be0a3a332c1430281197e0038013094e12a4159803f069208d411782290446197c1108337055a13d427b82a705520c8c19582148cc7002400a8007002612a4159803f069208d41178227066e08b415683430ace0ac232fc21b042a197a330c0070026129c25484c3099613cc15382a9055a0c7c19a8211043e0c9a32fc0070026129c105832304260a9c19484cd0551) (q (ReplayFast.packedGroup 5 0xacc01f834904320ca410f832f05520aac2b284f707260ab419a822d04660d0c1a382b1048a0ec42da4663800200141a5835d0566089c331822d07660ec411985b5048a0d1a333c0150006003c00380130cca051c3378437099a13d428f85170cae19042c784850ca119c6001800f052219dc0ac866f086e069c171819d052e064c1f08189051a05fc16082d7059e059a33cc011089a005c12b84190be919a6000800b00120054001800f000e004c002801107ae0f641a5835d06be129c2548033050e0a4415182b3007e0d2411a822f0cca051c229866f07de10dc14584c3099613cc22c82a70552195c15682850abe0cdc0a68221056a0ca40a98213057a0c840ad820102c20c3c0b381ef059e07940ba81db02fa07440c38191033619a40d881bb038a0bd40e7829b03b213840f181ed061a07fc330831f045a0cf41088233055e0c9c1a3855d0b1e0cbc1228659055609e41c985b48cd3000c00782910cde10dc0d382e3033a0a5c0c983e103120a340bf82c302ee0b440b4466f8002002c00480150006003c003801300220f5c1ec834d06be129c254844d002e006c012800d050e0a4415182b3007e095c12d8267069208d41178665028e114c33b815902be19bc0d981a9033e06540c581810cd20b3c0ba817d030e06440cd81a5035e19e429985610a8e14f421a85310a5e0ab4154828b066e088419482130ce212cc25a84c308b20a9c1428321029a080415a830f02a607bc15e81e502b6076c0e8866705a205dc16c817f05260624214844f032606740d381b10376071417a81cf053607640f181ed061a07fc330833d055e144c2fc80d701ca04cc06f8111027a02fc0618101025e185c310858b0a16179c305466782d2199a338c2a3056600fc1a482350cca051c14c82ed038a073c0ec81e303da0c340ff8207041e0c9410e83330ce2142422782af05260cf416b833502fe087c0c48327032608440ce8209034e08040d8830f05de07bc0e381e503b60742338c0010016001400883d706be113400b828705220a8c159803f04ae0d2411a865f04060c440f881e703ba074c332814708a619bc0d981a9033e06540c581810ce20a4c16b82d902fe0b440c481690326199c0ce815b034e0af40d8815305de0ad40e382f7029a074414d828503b60bf420881e503de0c3c100831904120c8410882a7064e12e410f832f066a08b419e823306860abc1a382b10a3e145c12283b30cd60a941d8867501760234336846508ea13642f085fb01a6037c060466d8002002c1a5835d005200b433281490cda16d42d9826f08c609cc1bb826b027e0a7426e862a8ceb0004008834b069a) (ReplayFast.packedGroup 4 0xe004c25384a905220a8c159803f069208d433281470cee05640af8165059a197c284844f055e0a4c19e82d502fa061c0c8819b0ce206c40dd81c5039e07640f181ed061a07fc330829905de071c0e881db03ca07bc18782010cde0aa427b84cd055a0a9c19a8321043e0864109466f800e004c254829105460acc01f8349046a19940a3867702b2057c0b282cd0cbe142422782af05260cf416a822702fa08840c38191033619c40d881bb038a073c0ec81e303da0c340ff866105320bbc0e381d103b607940f7830f0402082410883270652087c109833506420ab427a82a68cbf002c001800f000e004c002801106be129c254844d002e0094016800d05220a8c159803f04ae099c1a482350cbe080c18881f103ce07740e98665028e114c33b815902be0594166866f0896115420a83ef0c2202a406c8101023e02ec06f8111024a01e404c80cd01a2039407981150bca177c1398465080e134433482990bb219e414982d502fa061c0c8819b0ce206c417781c705ee074414d81db093213840f281ef061e080418c8209054a084433182210cd6084c19082a7099a13d433382a9055a0abc193833d066a087a335c001001200540038013000a0d2c1ae84a70952)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4000000004000002000080041002040041000090040020040000010402010260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000004000002000080041002040041000090040020040000010402010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x69d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2020220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa3c0f3866d03ba074c0e446658002002c00480150006003c003801300220f5c1ec835f07ca0fa425384a90a4e113400b8287051a0a44159803f04ae0d2411a822f0cc20aa4333814708a608b419e866506860abc05481010562142405d81110ace158404980e5055a0a5c19b82e5044206cc19481bd0426082c10181fb03e607a40ef81d5039607040db82e90342065c0c681830ce2130c22c845b054e0a141458321029a080415a81f9057207c415f81e702ba077416281d302d60bdc169829b05b60a4c21485130bf119c60038013002213143308667028e0a6431f82f3097206d433182e70526067c16c819503160602334c0010016000c00783d907ca0f9c146865f02b20b040b482c905860a3c0ad83ef057a0a2a335c0010016002400a800f000e004c00884c50a4e0acc01f8349046a1984333814708a619ac116833d0cca08cc1a182af0152036408f83470562142405d80df024a09142b385610aba01fc04980c3022a19a42f683eb084a116c30584b90c7d19a60008009000600441a5835d069e0e9c1d1844d002e00b412b844b082a17942ef827308e616c2331c011089a005c12b85150bf119ae000800b0006003c0038013000a00441ec834f07ce0fa4253844d002e095c33082a9044e088419482130cd60a9c190820103f207c40f381dd03a607240df81b50cda0a3c1f7843708961054145829705ce067c0ca818b030219bc14c82f10366198c08f8669024a101c08a85de8cdf00040058003001e001c00983d707ca129c2548287051a0a4433082a909e611641568285066a053410f82b5064e054c10882bd063e056c0ff82c303ee05a40f782d103ca05dc0ed817f03a206240e38193037a06740d982e48cdb00040058003001e001c00983d707b20f9425384a9050e0a34148865f02b20b0433082a905920b440bb817f0312064c0ce81a7036219b414c84f308b2116c156828505160cd40a6821f056a0c9c0a98211057a0c7c0ad81ff058607dc16581ef05a607940bc81db030207440c581c7032a06f40cf81b3035119b600480150006003c003801307d2129c254866105520bc417781b3038e0b940e8829703b6151c0f282ad03de0cd40fb821f03fe0c9c108831e8cd700040058003001e001c009801107ae0f641f283e707d2129c2548287051a0a4432f8159058219841548667028e13d426184b9055a0a6419a821f064e0844104820103f207c40f381dd03a6072417881b30352067c0ca818b030205e4169866b08221054142828f029a0b2416582b505a20b0c0a9817702b60af40bf828b031210d40c9829705ca0672335c0010016002400a8003001e001c009800500220f5c1ec834b06ba0d7c1f283e707d20e9c1d184a70a4e113400b8025050e0a3414882b3007e095c13383490cbe056416086610552199c0a384530cd2198c14782c905960b44161817705b2056c0bf82930312113c0c98617033a069c17281b1052e0bbc2b084350a5e071c17b82b10516074414d8343057a076c263815303ca17e415a81ef014605340fb80bb050a07fc0428419040e17f41078261064a052c10e832d04da0ccc115833b06820abc1a38589048a0aac1c985b28cc7000c007801107ca0fa42268025051a0a44133865f02b20b040b382cf0cce051c229843708960a5c30882e5089e0674149819305ae06240bf46698006003c008834f07ca0f9c2268017051a0a4412b865f02b20b040548101023e02ec088812500f2024c07281150cd20b44164828f0896198c23285de8cd3002c001800f00220fa42268017001a095c333814702ee0b640bf82930312113c0c985f5033a106417285d9086a0a5a331c00b0006003c00883e507d2003414682910cbe05641608167059e05d40be81870322066c333814708a60fbc21b844b0bb20a5c33182e303fe06c40fb82ef03de071c0f281db03a1199e0a181408cc7000c0078007002600441f284a70952113400b8025051a0a4412b82670cbe05641608167059e1984154866309ea0ab419a821f064e0844104820103f207c40f381dd03a6072417881b305ca06740c9818902fe0b5c1498419089e17d430880e502220402331c001001200540018007002600441a5835d069e0e9c1d184a7098a149c2268017004a00b4159803f04ae099c1a4866105520a9c31f831f0ace084415883270686087c112866306760d1c15782450a1216c43088273023e179409281148ccb002400a80110a4e113401282b3007e099c1a48235045a0cf41a182af056214242c786168cc7002400a8007002612a42938225066a08ac15683410ace0ac2330c0010016002400a8003001e001c009800500220f5c1ec834f06be0f941f383e90952149c2268017050e0a3414882b3029e00fc12b83490cbe05641608167059e05d40be81870322066c2a285650a7a13dc26584cd0a820ac414b82ad05320a9c1a182e3045a06c419a82ef043e071c10c81d10426076c19081e5040207bc0fc81f703e207fc0f3831f03ba08440e9821703920bdc10e82f105360ccc0d9833b05ca0abc0ce8193031205fc0bb82d705a20a4c0b482c90a260b0c147815b08aa0fbc14582bd02a60adc15a8289029a112c20a82850832181c04280bb013a028c2ef84070bed197e000800b07ae0f64143814f02a2055415d815305160ad41ee814d0509) (ReplayFast.packedGroup 4 0x72c17882f3039206d40e982e703ba067c0f3819503e2062c0fc818104020b641908293054e10a433180a301ae02ec06f807f018617b41f584250c1519be00a8003001e001c00983e507ce0fa425384a9051a0a4432f815905821984154866b08aa14cc147829705920b440bb817f0312064c0ce82e50366089c1108329042619bc14c82f10392074c0ee81e703e207e4100820906420844153832709ea087c19a82ac8cd700040058003001e001c00983d7069e0f941f383e9094e12a4143828d0522053c33082a90cd60a2415b866905a205dc0bf818903260674332822704420ca4109820b040607ec0f981e903be07540e5866f05320bcc0da867102b60b0c336828f086e0a5c17281b305e207240e981dd03ce07c40fc820104120c8410882a7064e13d410f8335055919b6001800f07d20a4433682cb052e0b4c1738179033e06040ca818a8ce3000400583d707b20a1c0ab82bd05720a2c15a83dd029a0a12336c0010016002400a8003001e001c00983d907ca129c254828d052219841548547086a0ab41458335057a087c0ad832705860844165820905a608040bc81f9030207c40c581e7032a07740cf81d30352072417881b28cdf00040058003001e001c00983d907ce0fa4261845b054e0a2c190866f04020a5c0fc843703e2)) (q (ReplayFast.packedGroup 3 0x6f4337822d067a0d0c15782b10a12159c156833704420ca4109820b040607ec0f981e903be07540e581c1036e0ba40d08197031a060c33182990986116422d82a7050a0a2c2f68321029a01fc10082b5017607e40a980a303e20af40f3815b03ba0b0c0e982cb05ee0b4c14d82db052610a428985f88cc7002c00480150006003c003801300220f941f383e9094e12a4293828d05220acc01f8349046a08bc32f8159058219841548667028e114c33584550a660a3c14b82c905a205dc0bf81890326067417281b30cde08b419e8343055e0ac428485670aba0ab419b82210652084c105820303f607cc0f481df03aa) (ReplayFast.packedGroup 2 0x10016002400a8003001e001c009801107ae0f641af83e507ce0fa425384a90a4e113400b8287051a0a44159803f04ae0d2411a822f0cbe056416086610552199c0a3866b08aa14cc147829705920b440bb817f0312064c0ce82e50366)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x4000000004000002000080041000040041000090080020040000010402000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000004000002000080041000040041000090080020040000010402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xbc414d81f7036607fc172831f033a0a9c0c984c703120a4c0bf82d68cdb00040048015000e004c1a5834d094e12a42b185490a7e007414882a9055a0acc01f8349046a198c0a38669059e19b4157833b067a08cc1a18335068e0ac410f823d075a0c9c2d1821104ba0dc4104820103f207c40f381dd03a60724339829905e219bc0d9844f05ca0a4c0ce82d7032606240bf46738002002c001800f000e004c1eb83d909160a1c1458291098611641538285063e05340ff82b503ee054c0f782bd03ca056c0ed816103a20b240e382d1037a05dc0d9817f05ca06240ce81928cdf00040058003001e001c009801107ae0f641a7835f0916113400b800d050e0a2c148814f04ae198c0a38669059e0bbc17881c705ee06cc0e8829b05ca076c0ce81e5032607bc0c481f702fe07fc18b817705ae0c7c15282d105260a9c16484290bf2130c0b080a301ca056c05d8111057a01e407b82b70bb20a2420884990bc919b60008009002a001c009834b069a129c25485490a7e00f415482ad056600fc1a48235045e0cdc11083290426082c33181470a1219b414185870cde0a6417781c703a2076c33981f103f2080418c8209054a08441b8837d064e168c10f823d066a0d1c119822c8ce7000400480150006003c003801300220d2c1a6835f094e12a4262848b091e11342b185490a7e005c00d801d004a00bc006829104ae096c1338663028a051c2298669059e079c18181dd03a6072417b82f1053606cc172819d032606240bf82d7052610a42fc80a301ae039405d80df0222021c04980bf01860324080863f0a3e1994338827506de179c305842b0c12115c308825d0b460124038805300ee011403a85d3076a1752338c015001e14e429b829f0a1612f4317466f8002002c00480150006003c003801300220f5c1ec834b069a0d3c1af84a70952122c22685490a7e005c0168031050e0a2c14882a9055a0acc01f8257069208d4117833704420ca41098663028e12cc25a84c308b20a9c1428321029a080415a81f902a607c415e81e702b607740b081d30592072416881bf02ee06d40bf82e70312067c0c98195033a062c1728181036605e416c81bd05a60a4c0e382f7059610a42fc81d10536058c09981db05fa057409e81e506060afc09781ef060e0ae4310861f03ee0a2413b850d0a1609cc23b831705420a7c14e82a5070a0dbc1b885bf0b46018403380568cdb00040058009002a000c0078007002600441eb83d906960d341ae835f094e12a4245844d0a9214fc00b801d004a00c4143828b05220aa415682b3007e095c1338349046a08bc19b82210652084c3318145028e114c3368299096612d42618459054e0a14190814d04020ad40fc815303e20af40f3815b03ba05840e982c903920b440df8177036a05fc1738189033e064c0ca819d03160b940c081b305b206f414981c705ee10a42fc81d105360394099866703b6044409e84f90a3a0c0c080812f053e184c310836f04ba09dc2d185bb00d601b4034466d8002002400a800700260d2c1a6835d094e12a42a4853f05520ab4159803f069208d4117833704420ca41098663028a051c17781c703a2076c0f281ef03ee07fc33684f90a3e1474153831f06420844100832703f2087c0f88335060608b414f823306de0d1c11e82490b460da42dd466d8002002400a8007002600441a5834d06be129c254844d0ac6152429f801d004a0a4415482ad056600fc1338349046a08bc19b82210652084c105820303f607cc0f481df03aa198c0a384530cd20b3c333866b05260b5c0bf81890326067417281b305e2072417c81d3053607740f381f103f2080418c820904220c9c10f8335045a08cc1a18347056208f41d685a304ba0dc430982a50202143c08880f30ca119ae008844d002e095c3318147085217e2334c0010016000c00783d707b2123424582870516053c0a882bb02b2057c0b382c705820a3c1ef828c8ccf002400a800700260044262844d0a92009401d82670cc6051c22980a301ca045c05d8111024a025c08081230c2e195432884570502148c32646658002002c00480150006003c0038013000a00441eb83d9069e0d7c25384a9091a122c22685630a9214fc143828b05220aa415682b3029e00fc1a48663028e133c1c983b305620d0c116833b066a0abc10f832d0a12147c19382ab0422162428d8209040207e40f881e703ba074c0e482f705e20a6c0d982e5033a064c0c4817f02ee0b440b486650c96138414482b7057a056c0b082c305920a341ef828e8ccb002400a800700260044262844d0a92009401d82670cc6051c22980b50216046c05d8111024a025c079811f0caa194430b82810a46115c326466382860502330c0010016002400a8003001e001c009800500220f5c1ec834b069e0d7c25384a9091611342b185490a7e005c143828b05220aa415682b3029e00fc12b8349074214941588343068208b419d8347066a0abc120821f065a16a419384cf0726084415582090b12146c10081f903e2079c0ee81d303920bdc178829b036606a40cf8195031606040bc82d905a60a4c16582c302b60af40a982b7056a0a240a684e1050a192c2088419021604e4088813d01ca04a42fb84070bc1197e0038013040e0c740ff82a703ee130c0f7829903ca0bbc0ed81d1038d) (q (ReplayFast.packedGroup 6 0xad4144814d050a104433d867d0ce209d41da86790b760a0c13b83790ca20a94079863d02220412338c35f002e095c33a829f0ce2142c25e80c90c46037c06d467d80220d3c226801704ae0ec41d782a50ce2125406485e501be034a33dc00106960d740168273093211d415283b10b69199e01e867501ae199c06f8283019219e4338466f8002002c00480150006003c0038013000a00441eb83d906960d741a7835f094e12a4262848d0916123c2b185490a7e00f4143828b05220aa415682b3029e054415d8159007e0d2411a822f066e088419482130416080c0fd81f30cc605140a38669059e05d40be81870322066c336828d058219d4330829705c606c40dd81c5039e07640f181ed03ea07f432f820f064a087419982e50ce60674161819302b6062415e817f02a60adc0bb82d7056a0a241688293029a0b24214866b050a0a3c05180d708b2104405d80df011a024c06380c9019a18fc28f86650cce0a0c2c385890cde08241088327043e0cbc19a82ab045a08cc1a183470562091412883ab0cf219ec14d82f703a607740f3830503e20a7c0fc8319054a0e441d885b509b212fc320467b8002002400a800f000e004c008834b06ba129c25485390a6a152429f82a9055a0acc01f8349046a08bc19b82210652084c1058671060607c40fc8319054a0e441d885b509b212ec23a84650c4d19e600480150ac6198c0a283b5075e1752337c015001e0d7c29d8535005a00bc100831703f20a940f8830706e6079c18181dd05fa074c17b829b0ce209d41bf83790cde171c2e08381070609cc14e82a1090618a2337c0010012001c009834d06ba129c2548663028a1984027806100a6019c022805b0ba60ed42dd46618002002c00480150006003c0038013000a00441eb83d9069e0d7c25384a9098a1234245844d0a7214d42b185490a7e005c143828b05220aa415682b3029e054415d8159007e095c1a48663028a051c1a9866d051a0b0433a852507c60e74158828f06860b2411682d1066a05dc10f817f064e062410881930412067410081a703f206c40f881bb03ce07140ee81cf03a607640e481e30cee07b40d981f5035207f40cf865f032a083c0c5832503020874196817905b20ccc169829304560cec1658429089e0abc16185f902b6028c06b82bd0176037c0a982b70126031c15a8289029a0a1422c82990c7e0bbc28f866105ee199c14d858905560e3c09f826f0292136425d847508ca189a33ac0010016002400a8003001e001c00983d707b2129c254848d0916123c2b185490a7e0a1c145829105520ab4159814f02a20aec0ac803f069208d433482cf02ea05f40c38191033606940d7866d051a0b0433a82af067a0cd410f83270422082410081f903e2079c0ee81d3039219dc0d981a9033e06540c5818102f20b4c33982c302b60af40a982b5029a0a1422c829905da07140e781d903c607b40fa81fd0cde0a5c29283e305620a3c1a182c906760b441998177043a05fc1928189041e064c32f819d0362069a337c35f052219a4167817502fa061c0c8819b05c60b940d8819d05de064c0e382f70312074414d817f03b60b5c0f2829303de131c0fb82a7063e07fa339c003001e1234247829102d20b2c168828f02ee0f8c0bf829703120b940ce81928cef001c00981bd05e2071c14c81d10986076c15381e5063e07bc0ff81f68ceb00040058009002a000c007800700260f5c1ec84a709521234245848f0ac6152429f828705160a4415482ad0566053c0a882bb02b200fc1a4866d051a0b0433a81bf036a06ac0d08197031a060c33b82970a4a0f8c158828f06860b2411682d1066a05dc10f817f064e06241088193033a069c0d881bb0ce60a6417782f10cde06cc14981a905b2067c0c08195031519ce000800b0006003c003801307ae0f641af848b050e0a2c148866d051a130c22c82a7050a0c7c0a681ff056a07dc0a981ef057a07940ad81db0586074416582f505a60a6c16d8513052519de000800b0006003c1eb83d909160a1c14582910cd20b3c0ba817d030e06440cd866d051a0b8c17381b1033e19dc0ca8299031611640c08285029a0ad40a982bd02b60b0c0b482d102ee0b640bf8293031219bc0c981bd033a06cc172466d8002002c00480150006003c0038013000a0f5c1ec84a709521234245848f0a9214fc143828b05220aa415682b3007e0d2411a8663028a19a4167817502fa061c0c8819b07be0f841ad828f052e0b8c0d881bb038a073c0ec81e303da07d40fe865f041e0c9410e83330cda19cc1088327043e0cd419e82af0cea06fc0da82e7033e06540c581810cee0a6422c8285029a0ad40a982bd02b6058416482d102ee0b640bf8293031219bc0c981bd033a06cc1724677852219a416782ef05e219bc0d9829305ca0b5c0ce817f0326062233ac009002a001c009835f094e12a42a4853f05520ab4159803f069208d4117833704420ca4109820b040607ec0f981e903be07540e482f903a60a6c0ee851703ce0a9c0f88321040207e2337c009002a001c009835f094e12a42a4853f05520ab4159803f069208d4117833704420ca410985150a260a9c14d832105ee08040e981f903ba07c40f3467386be0a4433482cf041219cc100829903f20bbc0f881c703ce07440ee81db03a607940e482f703de) (ReplayFast.packedGroup 4 0xacc0a7803f04ae0d2411a822f066e088419482130416080c0fd81f303d2077c0ea81cb0cc6051c33482cf02ea05f40c38191033619b414686750cc20a5c17181b1037607140e781d903c607b40fa81fd0cbe083c192821d06660bcc17781b5038e0b9c0e8819f03b606540f2818b03de06040fb817905a619bc157833d06760cd41198343043e0cb41a382b1064e09141d982110412080418b81f903e2079c0ee82fd03a6072417b82f1053606cc1728673033a0b0c0c9815b03120af40bf8153056e0b5c15a82890526053433d844f0cd60a140728411022203dc08585e50bc2125423284d1054a0ec42da839106ee0aac32484ef053919be000800b00120054001800f000e004c00283d707b20d341ae834f06be129c254848b091e14e429d85630a9214fc0178031007a0a1c145829105520ab4159814f007e0d2411a822f066e088419482130416080c0fd81f303d2077c0ea8663028a051c33482cf02ea05f40c38191033619b414686750cc20a5c17181b1037607140e781d903c607b40fa81fd0cbe083c192821d0666142433781b305e2072417c81d3053607740f3830503e207e4100831904120c8410882a7064e147c332821f066a08b41198343068e0ac4122824904a20eac333866b05260b6416881690586056c15e8153056e))) (q (ReplayFast.packedGroup 3 0x5140a3866d051a19d433082970cd20a6425984b50986116415382850642053410082b503f2054c0f882bd03ce056c0ee82c303a605a40e482d1037e05dc0da817f05ce06240cf8193032a06740c582e5030206cc0bc82d9037a19dc1698293038e0bdc108816b089e19ac0e8829b064e0b1409981db043e0cbc0ae813d03ca0c0c19a82bf025e07bc116833d0572187c31081f704660d0c1578289093213842858317068e0ac415282ab053e09441d983ab079e19e2334c0010016002400a8003001e001c009800500220f5c1ec834b06ba0d3c1af84a70952122c247844d0ac6152429f8017050e0a2c14882a9055a) (q (ReplayFast.packedGroup 1 0x3c0038013000a0f5c1ec834f06be129c254848b091e158c2a4853f002e0a1c145829105520ab4159803f04ae0d2411a822f066e088419482130cc6) (ReplayFast.packedGroup 0 0x2002c00480150006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x4000000008000002000080041000040041000090040020040000010402000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000008000002000080041000040041000090040020040000010402000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18489001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x8000000000000000000000000000000080000000000000000000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83db0015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x800000020 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x144c11d823d0486091429283b30756199c0ce82dd03260a540c4835902fe05dc0b8816b0cd2197c14782cb05860a341d685a304ba0dc430985870549197e000800b0006003c009801107ae0f641a6834f06be0fdc1fc84ab095e113400b801b003a00c414282870516053415a825704b619ac0a3845307be0d5414682c502ba0afc15c828908ca11d42fd85e309aa097431182770b3d19a6000800b07ee0fe400d803b04b619ac0a4826f027e10fc1c3866905960a3c1aa85e90b5a0a041cc82a10a1a18c2334c001001600441eb83d906960d341ae834f07ee0fe42268017003a00b414282870516053415a8153057a056c12b81630586057414682bf075a168c15c85b504ba0a2413985e48cdf00040058003001e0f5c1ec83f707f20a14143828b029a0ad40a982bd02b6069c171819d052e064c1f083e303120a34147817f058605dc0b882ca8cdb00040058009002a000c0078007002600441eb83d9094e12a41fb83f908ba113426084c909e2006c00e8025007a0a14143828b05320a9c15482ad0566053415a8153057a056c12d82670cd605140a384530c2e1844141858104ba19b42b08433086e17c4338866f02de05240ba826f02fa04fc0c38191033606940d782ed038a073c0ec81e303da07d433481fd074e0ea429383e507ce0c74158865f051a083c15282c3064a198410e83670666171c115824d068e0d02336c003001e0044335814708a619b424686630cca09840a5826c8cdb00040058009002a000c00783d707b20fdc1fc845d00360a14143828b0532053415a8153057a056c12d85f10bda14e42b185370cda076c0e881c705de06c40d3819d032606240bf817702e219c40b7817502fa061c0c8819b05c60a5c1f083e3051a0a3c16582c28ce300040058003001e0f5c1ec83f707f20a14143828b029a0ad40a982bd02b605840b482c905860a3c1ef828c8cdf002c00380130022131425584ad095e113426480390cd6051c229826d08ca052c2fd826109da18142fe827f09be191a336c0010016001c009800500220d2c1ae84a7095212ac257844d098213242788031054e0aa415682b3007e0d2411a822f066e08841948213064208040fc81f10cd605140a3845303ca0c0c0f781f703fe0c5c18f82a504220c9c10f832f066a08b419e823306860abc1a382b10b120914126825107660ec41d582ab0baa0e4427c83b50b6a170414f846504ee17ec26a862e8cd7050c0a046698002002c0048015001e001c009800500220d2c1ae835f094e12a41fc845d095612b4257844d098213242788017003a0094018803d05320a9c15482ad056600fc12b8267069208d4117833704420ca41098321040207e40f881e703ba074c229844f0bea028c06b80e5026602ec06f8111027a01fc0608101025e185c3088283092a097433482970bda0b8c2b181b105de071c17b81d10536076c0f281ef03ee07fc18b831f054a0844193821f065e0cd4116833d04660d0c15783470562144c2c48245049a0ecc1d882ab072216d42e0846508ea09dc2fd84d50c4519a6000800b00120054001800f000e004c002801106960d741af84a7095212ac257844d09821324278801700620a9c15482ad056600fc12b8349046a08bc19b82210652084c19082010ac2123c151830d061e07fc18b81ef063e0a940f2821103b60c9c0e8821f065e0bd419a829b045a0cf41198343055e0d1c15885130b12091412683b307620aac1c885b50b82119423a82770bf6135431146678002002c001800f000e004c25384a908ba130426484f105320a9c15482ad056600fc1a48235045e0cdc110832904260c8410081f903e2079c0ee81d303920bc40d981a705ca06c414b82ef091e071c15181d1061e076c0f781e48ccb00040058015000e004c008834b095612b4257844d099213c400b8025001a095c133844f0bea028c06b80e50176037c0888099017a030408086570c2e18442c8844b0bba17ea330c0010016001c009800500220d2c1ae84a70952117425584ad089a130426484f1002e00840128299054e0aa415682b3007e095c1338349046a08bc19b82210652084c190820103f207c40f381dd03a6072417881b30352067c0ca818b03020a3c33082cb04c60d641c3817102ee0b640bf82930312113c2fa819301ca067408881a705ca04040d882ef038e07440ed81e503de07dc0ff8317063e0844193821f065e0cd4116833d04660d0c15783470486091433286170b12163c2c382ab05620a941c98391076216d2332c009002a000c007802304ca14cc2d5839f052d198e005800f0026004425584ad095e113400b802504ae099c22785f50146039405d8111010a04042fe83f30c211986000800b000e004c00884a709520fdc1fc845d095612b4258844d09821324278801700360a6415382a9055a0acc01f825704b60d2411a822f066e08841948213064208040fc81f103ce07740e981c905e206cc0d4819f032a062c0c0828f059605c40bb82d902fe0a4c0c4844f0bea064c05182df01760a5403e808908ae183430785070bd5197e000800b001200540038013094e12a422e84c1099213c414c82a705520ab4159803f069208d4117833704420ca41098321062a0c5c18f81f7042207bc19381e5043e076c19a81d1045a071c1a182ef056206c42b082e3052d) (ReplayFast.packedGroup 4 0xa14143828b05320a9c15482ad0566053415a8153057a056c01f8349046a08bc19b82210652084c190820103f207c40f381dd03a6072417881b30cd60a4c21b848d0cde0a34161816902de0b5c0bf8189032606740d382e503620a5c17783e9038e0a8c0e8830f03b607bc0f2466f8002002c001800f000e004c1eb83d9094e12a41fb83f908ba130426484f1050a0a1c1458299054e0aa415682b3029a0ad40a982bd02b605840b3816d007e0d2411a822f066e0884194821306420804335829305aa05f40c3819103360f841f2829705460b8c18781b103de0bbc0f281c703b60742336c003001e0f841f286668cd700040058009002a000c00780070026001400883d707b20d2c1a6835f094e12a41fb83f908ba12ac256844d098213242788017003a008c0128285050e0a2c14c82a705520ab4159814d056a054c15e815b007e095c1338349046a08bc19b82210652084c190820103f207c40f381dd03a619ac0a2814708a6113c2fa80a301ae039409980bb01be044409e807d00fe021404780950182032407b80fb020204bc336826508ae115429986710bda05bc29d8563091214dc0ba817d030e06440cd866f03620bbc0e382f703a20a6c0ed81e503de0c1c0fb81ff062e0c7c1088327043e0cd4116833d04660d0c15783470562)) (q (ReplayFast.packedGroup 2 0xad40a982bd02b600fc1a48235045e0cdc110832904260c8410081f903e2079c0ee81d303920bc40d981a9033e06540c581810cd60a4c16c81710cde19c40b782d702fe06240c9819d0cda0a3416182cb051e0f8c1f386668cdf00040058003001e001c00983d707b2129c25483f707f2117426084c909e2) (ReplayFast.packedGroup 1 0x2002c001800f000e004c1eb83d9094e12a41fb83f908ba130426484f1050a0a1c1458299054e0aa415682b3029a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x4000000000000002000080081000040041000090000020040000010002000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002000080081000040041000090000020040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83db0015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x800000020 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xb94193819d043e064c19a8189045a0cf40bf8343055e05dc16b823902e20a4c11e82cb0bea0b0c072828d02220d6c2d1810106fa184c2c382a48cdb000400580070026001400883db06960d341af84a9089a005c14782570cc6051432f82ad05220b440bb817f0312064c0ce82e5036606f40e381d103b607940f781f703fe19b4100831703f207c40f381dd03a6072417b81bf05e20a6c0da829905ce130c0cf82a7032a0c7c0c5821103020c9c0bc82d9043e0b4c1498335059608b419e82c306860abc14682390a260d6c11e85f90b4603941be8111054a04142c3850f0c7519b60058007002600441af84a9089a005c00682570cbe0ab4104832104220a9c19384c3043e0a642ec833505e60bc403c833d036a0be405d82af05ce0a6c0518517033e17e40ca82930316060416c46698002002c0038013000a00441ed834b069a0d7c254844d004a0a3c1338663028a051c229865f055a0fdc22c829105320b3c1798175036a05f41738187033e06440ca819b03160b8c0c081b105de19a414982d705b205fc16881890592064c160819d051a0b941ad81b305e2072417c81d3053607740f3830503e207e4100831904120c8410882a7064e087c19a822d067a0d0c15782390a3e08f42d1837d06de0a9414f85870a1e12f4309862f01b2037c06446698002001c0098011069a0d7c25484c5089a005c00d8025005e00f4006828f04ae096c1338663028e114c32f82ad083217d405180d701ca02ec06f8111010e024c05f80c30192033407b8101021e18fc308861308ae0a0c334866d05920b440bb817f0312064c0ce82e503660bc40e482f903a60a6c0ee81e703e207e4100820904220c9c10f8335067a0abc28f86610bce142c13a84bd0c5d19b6000800b000e004c002801107ae0d2c1a6834f06be12a42268017050e053c12b8663028a197c15681610582056c14682bd06b60adc14484110bca177c268866d05360bdc0e981dd03ce07c40fc8201063208241088327043e0cd4116833d06860abc11c8587047a0a941be85a28cdb00041a6801b001a096c3318147098e138424c865b0a3e190433084bd0bcd19a63318145028e197c21586088ccf00040058009002a003c003801300220f6c2958529089a005c00682570cbe0a8c3338669052e17b407c812b022204f4070813b0cae132c26484cd05320a442ec82a7059e0c8c101831103e2079c0ee81d303920bc40d982e5033a064c0c4817f05ae0a4c20c85f48cd300040058009002a003c003801300220f5c1ed84a7089a0094143828f04ce198c0a384530a6614f4298852f0c220aa405480d9023e0ca405d80df024a084c03c80850126025405f80c3019a04541058203062207c40f381dd03a6072433482930cda19bc142814d056a054c15e815b02c20b240b782d702fe06240c9819d034e06c4338829109821174153829906420bbc10081c7061e07440f781e503b519c6000800b0cd60b4422e82d905320604178818b036606540d4819e8cdf00040058007002600441eb83db069e0d7c262844d002e00e4143828f029e095c1fb845905220a6416782f105ae06cc0bf81a90312067c0c98195033a062c0d3818103620b6417782d105ee0b2414d816102b60af415b82890822179430384e108ee09fc323466d8002002c0038013000a00441eb83db069a0d3c1af84a9098a113400b801b001a0a1c147814f04ae096c331814708a6197c15684ad05220b3c16b817f0312064c0ce81a7036219ac22c83fb053218fc17882ef0366071c17b81a903a20a6c0cf81db032a07940c581ef03020c3c16c820105a20824164821102c20c9c0ad821f057a0cd415b833d05120abc2ef851f0a2e13443058641097a179a335c0010016001c00983d7001a0a1c14782850bb2053426182b5054e054c19082bd0402056c187816103de0b240f282d103b60b640e88181038e062c0de8195036606a40cf46698002002c003801300220f5c1ed835f0952113400b800d050e0a3c12b865f055a17d42fc8419095a0a142ec8291029a130c15a82a702a60c8415e820102b60c3c0b081ef0592079416881db02ee07440bf8189032606740d381b10376071417a81cf0536076428981e3055e07b419e830d066a07fc10f831f064e0842333c015001e0044226802504ce198c0a384530146039405d811100fe04042f685330c21197e000800b0012005400780070026001400883d707b20f6c1a784a70a5614a42268017001a0a1c147814f02a2095c32f82230cc6051c2a685670a92151c27984f109ea13dc2a582a3052e0a6414882a705520cac10a832304060c440f881e703ba074c0e482f103660b940ce8193031205fc0bb82d1059205840ad81570cca0a2c2f682bb057a01fc07c8159056e02ec088815f0512027405180e1058e1764167841105ae177c1498407089e10642fa46658002002c007801107ae0d3c1af844d002e009401e8287051e095c1338663028e114c1f583dd050a053415a815305720554144815902be0b1c167817505ae05f414981870852113c0c886610336030c17180df0362034c06b80d901ba0bbc2fa85f90c22184c17b844305060a6c2f284e70a26126432d466382860502330c01108a6113c305465f801200540038013095214b401f8255046e08c41148339045e0ab41a285670561) (ReplayFast.packedGroup 5 0xca410f82a9066a1334116833d054e0d0c15783230472080c11e831103e2079c18181dd03a6072417881b305ca06740c9818902fe05dc16882c902c20b040ad828d02ae0d6c2d1866506de147414f4667802a001c0098011094e12a4331814708a6197c15683210ce20a9c26682a90cae0c9c04c821f01760cd4053833d055e142428f860a8cc30004005800700260f5c1ec83db094e12a4143828f029e054433181470cbe0ab414582bb02b2057c163866f02ea05f40c381910336198414c84c30996116422e866d054e0aa4148832904260c8410081f903e2079c0ee81d3039206fc0da86670a12113c1578293067a0b6419a8181043e062c3348195036606a40cf466780120054001800f002214ac294844d004a099c331814708a6199c214829305b206040c58195033e0b9c14b8533091e184415180a90cd602ec03c46618002002c0048015001e001c009800500220f5c1ec834b069a129c254852b0a52113401282670cc605140a384530cbe0ab4330821304320ca410f82a9066a14fc29e84cd045a0cf4151865d052e17b41538343055e0d6c171807f064608e428481b1017608f417780a90b46071c309837d03a2161c15281db0632079418781ee8cc3001c00984a90cc6051c32f82ad0ce2199c284844f055e0a4c19e82d7066a05fc10f81890cc206740c9467180120054001800f002214ac2948663028e10a425c8293054e0b5c190817f040206240fc819303e206740f381a703ba06c40e982ef0392071c17881d10366076c17281e5052e07bc247830f0545198633481b30cc119be000800b07ae0f6c143828f02de0b3c164829102c20fdc0ad8285057a05340a982b48cc3002400a8003001e001c00984a70a5614a40d382e503620a5c177853d091e071c15482a303a20c9c0ed821103ca08240f78201061d19b6000800b07ae0f6c143828f08b211741428291029a0b4415a82c902a605840ad82bc8cd3001c00984a7037a071c0e881db03ca07bc0fb81ff0cd20a9c26684c305520a6419382f10422072410481d3040207740fc81f103cd19a60048015000e004c253852b06420c7c1008211061e0c9c151853f0551199e000800b00120054001800f000e004c002801107ae0d2c1a684a7095214a42268017004a0a1c147825704ce198c0a2814708a6197c15686670a7214ec29f848f0a6e0aa414b83290426082c10181fb03e607a40ef81d5039619a4142814d056a054c15e815b02c20b240b7817502fa061c0c8819b05c606c433684ad09821174153829906420bbc10081c703f207440f881db03ce07940ee81ef03a607dc0e481ff062e0bc418f81b30422)) (q (ReplayFast.packedGroup 4 0x199c157833f066e088419482130416080c18881f103ce07740e981c905e206cc172819d032606240bf81770cca0a2c2f682bb0cda01fc07c8159017604440af80a301c20b1c337867105ae0a4c22785f5095a10642ec46658002002c0048015001e001c009801107ae0f6c1af84a7095214ac294844d002e0a1c147803f04ae095411b8663028e114c32f82ad0cc215942b1856105520a8c14b8667055e0cfc19b82210652084c1058203062207c40f381dd03a60fac21283f907ba0a44142814d056a054c0aa815902be0b1c16781750ce20b5c0be8293030e113c0c8819b05c606c417781c705ee074414d81db03ca07bc187820106420a9c2ad84c70c1617e406180df01ad199e000800b00120054007800700260044262844d004a099c331814708a6197c33085650ac615842c785090aba184c05480d90176037c03f8093018617b41f5842507f2116c30584b90c7d1986000800b00120054001800f000e004c00283d707b60d2c1a684a7095214b42958529050e0a3c01f82550cc605140a3865f055a0ac41a2822f066e088410d82150cc20fac212843509160fe422d83dd052e0a8c1488299050a053415a815302aa05640af82c7059e05d40be81870322066c17181b105de071c0e881db03ca07bc18782010412084433382130432) (q (ReplayFast.packedGroup 2 0xcdc11083290426198c14c84c308b60a9c14583210cda08040bb830f02fe07bc0c481e50326076c0ce81d105ca071c0de81b28cc700040058009002a003c003801300220f5c1ec84a7095214ac294844d002e0034143828f029e054401f825704aa08dc33181470cbe0ab433085650ac6158415482a3052e) (ReplayFast.packedGroup 1 0x10016002400a800700260f6425384a90a5614a401f8255046e197c15686610aca158c2b082a905460a5c33382af067e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x4000000000000002000080015000040081000090000020040000010142000260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002000080015000040081000090000020040000010142000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x113400b8025005a00f4143828d029e095c133866902b20b040b383290426082c101866507720f2c33985630a7e122c24782b105160a5c1a1822d066a087c1938211041208040fc81f103ce07740e981c90cbe0a9c26184c109720a6414882f1059e06cc0ba82e502fa06740c38193032206240cd817f05c605dc16b81b105a20a4c1778169089e071c17b82c303a20a6c0ad81db098e0af40f285f902a60adc0f780a301ca0ad414481f7017604440a681ff062e021404a80f702020a1410386130822106410782830bca177c19282730932138423b840b065a0a9415583bf07920e4c2eb8647008e17fc029838f00a2173a32fc0010016000c00783d707b60f7c143828d0cd2056416081670cbe0c7c0a981ff056a07dc0a681ef050a07941fb845903b60a4414c81d1059e071c0ba82ef02fa06c40c382e303360642339c0010016000c007800700260f6c1ef83e307ce0a3433481590582059c0b6817302f606140c7819905460c440f881e703ba074c0e48673052e0b840d786770532130c22e82a7052219d416781ff02ea0c340be81ed030e078c0c881d90336073c17181c5037606c233bc00100160054001800f000e004c00883db06be0f7c2268017051a095c33481590582059c17882ed0366071417281cf033a07640c981e3031207b40bf830d03fe19d415384cd09ea130425c8291059e05d416b817d0526061c227819103360b8c0d882ef05ee0a6c26385f90146035c05d80df00fe026406185ed0cae0fac212855b0c1519d60048015001e0044296844d004a099c190831f04020844187832703de087c0f2833503b608b419e81d106860abc0e382b10a1219b42c785ed0c2601fc05d80a88ce700040058009002a000c007800700260f641ed852d0a66158421a866f05620a2c0be8343030e08b40c883350336087c0d28327035e08441048201061e07bc0f281db03a2071c3388291098211741538299063e0bb40ff81c5061a073c0f681e303b119c6000800b0006003c003801307ae0f7c143828d0cd205641608167059e19c414c84c308b20a9c142831f029a07fc15a830d02a607b415e81e302b6076416181cf02d2071416881bb02ee06c40bf81a7031206740c9467180220d7c2268017004a095c13382ed05de071417a81b1039e0a6c0d381d9033a078c0c981ed03120c340bf81ff05ae0c7c14982a70852113c26386110bf2040408880e48ccb00040058009002a000c0078007002600441ed834d06be0f7c1f183e70a5a113400b801b004a0034146825704b6099c33481590582059c33282a70986130425c829905220b3c0ba817d030e06440cd81a5035e0bb40e281cf03b2078c0f6867105460c4418681f103fe079c10381dd041e074c19281c9043a199c19982970a66158421a853105620d0c116833b066a0abc10f85090a3e0c9c30882110152036408082090176037c088820100f2022405f80c301d20c3c2ec860b03de179c0f281db03a2071c17a82ef053606c428b850b097a069c31082dd08c2118c30682948ce3002400a8003001e0f7c1f1852d051a19a40ac82c102ce158c24782b1052e0d0c333822d03920cd40e9821f03ba0c9c0f3821103e2082410081f88ccb00040058009002a000c00783d707b60f7c1f1852d050e0a3433481590582059c19082010cca158c247865f05620a5c0a98343056a08b40a68335050a087c1fb8459064e0a4414c8211059e0c7c0ba81ff02fa07dc0c381ef032207940cd81db05c607440d881c705dd1996000800b00120054001800f07ae0f641ed83df07ce14b4143828d05460c3c0f781e503b607440e381bd036619942998561086a0ac41458343045a0cd410f832704220c7c0ff830d03da078c0ec81cf038a06ec0d881a7033a064c0c4817f02ee19bc0be81870322066c0d281af05da0a6422c845d050a0a440a682d1056a05a40a982c302b60af2337c0010016000c007801300220f6c1ef844d002e0094146825704ce19a40ac82c102ce05b40ba82d5059e0a4c1488429089e12b430885f50202044407246658002002c001800f002600441ed83df07c6113400b828d04ae19a40ac82c102ce05b414b866d0bda199403f81910176061c051817d02ea0b541678293052210a422784ad0be919b6000800b0006003c1ed83df051a19a40ac82c102ce0fe422d829105320b3c1778175036205f4171818703360642335c0010016003c0038013098a01fc04985ed07f2116c31f46698002002c1eb83d9050e053c0a881550576054c14582b507ba053414246678002002c003801300220f6c2268017004a095c13384c3098212e414c829105e20b3c0d9817505ca05f40ce8187032606440c482dd02fe0a5416b845108ae0a4c308842f0bea040408880e48ccb000c007801107c611340128267052e17b4172807f05ba02ec14a80a908a2115c30846638002002c1ed82e305ca06c40ce82ef03260a640c4845d02fe0a440bb82d08cc3002400a8003001e001c00983e30a8e13cc14b829905c60bbc0d8465f8002002c00480150006003c1ec83db07be0f8c296828d0ac6122c24782b105160a5c1a182bd045a056c19a82c3043e05a4193816f042205d418f817d03fe061c0fb819103de066c0f282e303b606c40e881c7037a0bbc0d9829905ca11740ce829103260b440c4817f02ed) (q (ReplayFast.packedGroup 6 0x14cc2f6865707d610942c9860a8ccf1984336465f8002002c00480150006003c003801307ae0f641ef83e3094e12a42968287051a00fc12a85630a9214fc245848f05620ab4154828b052e0d14117833704420ca4109820b040607ec0f981e903be07540e582f3036a0b9c0cf81950316060433b865f09820fdc15382850642053410082b503f2054c0f882bd03ce056c0ee82c303a605a40e482d105e205dc0d9817f05ca06240ce81928cbf004432f82a70972199a33bc509089e0abc149833d05ae0cd40bf821f03120c9c0c98211033a08241728201036607e417881f10392079c0ee81d28ccf00040058003001e001400883d7069e0d7c1ef844d002e00b4143828d029e095c333867302fe06240c9819d05be0b940d982f103920be40e9829b03ba079c18281f103f2080418c820904220c9c10f832f066a0cf4157851f0a2e17e414982d905a205a4161815b057a054c15b82b50512053414284110ce2036408f80df024a033408a85e50bbe09cc24c84e109a20a941558641077e0f4425e85c306f20a7a338c011089a008c012803d04ce1844309826508ae0a0c2c38589052a0a9415583cb077e0f242eb46678016001c0028011089a008c012803d001a099c05180e50176044403c80f702021764308861304ca0a0c33381e703e207e4100831904120844193821f065e0cd419e82af0b0e162415282ab07220efc1e483930bae0e6c2e846678002002c001800f00220f5c1a7835f07be113400b8287051a053c12b866902b20b040b381dd05fa074c0e482f705e2199c14d81b307960b940ce8193031205fc0bb82d102d20b0c0ad82bd056e0a2420885e508ee0a741de83c70bad197e001800f000e004c00883df098a11340118025007a0a34133866902b20b040b3831f064208441008317064e07e410f832f03e20cd40f3833d03ba0abc0e9850903920bc40d982e5033a064c0c4817f0ce6028c07280bb0222024c080863f0c22184c33382650506161c2c483cb054a0aac1df83c90bad19be000800b00120054001800f000e004c00883d707b20f6c1af83df07c6129c254852d089a005c012802d006200f4143828d007e095c1338255096612d426184cb09e6116422d845d054e0aa4156828505160a4418f866d029a08442b1848f056a0c9c158829702a6087c1a282bd066a08bc0ad833d066e0b0c157822102d2142419482d104260c84100831703f207c40f381dd03a6072417b81bf053606d4173819f032a062c0c082d9052610a428985f901ca04cc088813d020204bc30986210c3e0a0c2c3827704e60a941df85c28cc700040058003001e0f5c1ef8287051a06f417781b30532198c22c8169050a0b0c0a6815b056a0af40a9466d8002002c00480150006003c00883d707b20f6c1af83df07ce14b42268017004a0a1c146803f04ae099c12a82a30cd60cdc110832904260c84100830f03de07940ed81d1038e06f40d981a9033e06540c581810cda14cc2b084350cde0ac4145817d068a061c0c8819b034a06bc32f82910ce20844193821f066a0cf415785090c22040408880e50ce605fc0c48193033a069c0d881bb05de0bd414c829b08b20a140a682b502a60af40ad82c302d20b4416c82930852144c2fc467382ee19ca32fc0010016000c007801300220f5c1ef844d002e0094143828d04ae099c25584ad08ba0fdc14c828505de05340d882b5034e054c0ce82bd0326056c0c482c302fe05a40b782d70526113c30885f502020444072466d8002002c001800f07ae0f641ed83df07c60a1c14682970cda0b9414585ed033a01fc0c980bb0312028c0bf81770ce60a4422e83f705320a14177814d03620ad4171815303360af40c8815b030e0b0c0be816902ea05ba339c0010016000c007801107ae0f7c2268017050e0a3412b866902b20b040b382cf05a20b5c0b48293058610a422785f502b6106415e828502a60ad40a6466b8016002400a800f002214b42268025007e099c12a8237045e0cfc1a282af056214242ae85650ac2163c30980a901b202ec06f807f0cd6030c2f684b907d6109430546618002002c00480150006003c003801300220f6c1af83df07c60f9c253852d089a005c146803f04ae095433481590582059c2a685670a92151c27984f109ee152c15882a3052e0a6414882a9068a0b3c1178175045205f411181870656064410a819b0646198410181c7062207440f881db03ce07940ee81ef03a60c3c0e482f704020bc414d83210366084c1728329033a08840c9822703120cf40bf82af05ae142414984290a2617e405180d70176037c03f80c30bda0fac30546658002002c00480150006003c003801307b60f7c1f384a7095214b4146866902b20b040b38235045e199415685670a9213c427a84f705620a8c14882a705520d0c167822d02ea089c0be8221030e0ca40c8821303360c843308201038e0c3c0e881ef03ca076a332c0010016002400a8003001e001c00983db07be0f8c1f384a70a5a0a3433481590582059c19b82210cca0aa42b2853f0a7a132c26484cd05620a8c14b829905220a9c1a182cf045a05d419a817d043e061c10c81910426066c19082e3040206c418782ef03de071c0f281db03a11996000800b00120054001800f000e004c002801107ae0f641ed834f06be0f7c1f184c50a5a) (ReplayFast.packedGroup 4 0x44415781010ce119ce000800b0006003c1eb83db07be0a1c146866902b20b040b3816f059e05a414882c307ee056c14282bd029a054c15a46678002002c00480150006003c003801300220f641ed83df07c60f9c296844d004a0a3401f826704aa19a40ac82c102ce130c26084b905220b3c0ba817d030e06440cd865f052e14cc2b08435091e14c4158828b054619ac1a2833704420ca4109820b04060c440f881e703ba074c33382ef0362069c0ce8193031205fc16b867305260394227811102021842333c00100160014008834d069e0d7c226801700360094016800d04ae096c13381c705ee074414d81db03ca07bc187820104120844193821f066a0cf415785090a3e145c30880a901b2040408f80bb01be04440928079017e030c06680e901e6045408c85d90c16179c28584bd0ca2188c32086210b0e162413984d109ae11b422f85df0c59197e001800f07ce0b8c0d882ef038e07440ed81e503de07dc0ff865f0cce0a8a330c007002613d433082a68ccf002c00a800f000e004c008835f089a005c012825704ce199c15384cd09ea12e4335833704420ca4109820b04060c440f881e703ba074c0e482f705e20a6c0d982e5033a064c0c4817f05ae0a4c22784c70bf2028c06b80e50176037c088807f0132030c08086110c26))) (q (q (ReplayFast.packedGroup 3 0x10a4227833d055e144c33885f90202044407246678002002c001800f000e004c1ec83e30cce0a64261845b054e0a2c3368673091e05d414b817d030e06440cd82e30362198c0e381d103b607940f781f70cde07fa333c0010016002400a8003001e004c00883d907b60f8c296844d002e00fc12b82550cce0a9c33685630916123c158828b052e0d14117833704420ca41098321040207e40f881e703ba074c0e482f103660b940ce8193031205fc33981750cee0b5c0be8293030e10a40c8819b05ba0b8c0d882ef038e07440ed81e503de07dc0ff83170cde0c7c32f821105220c9c256821f065e17d419a80e5067a) (ReplayFast.packedGroup 2 0xab433382a90aca14fc29e84cb0992133415882a30cd60a5c14c8291054e0d1419b82cf044205d410d817d042a061c19181910406066c18882e303e206c40f382ef03ba071c0e981d103920bdc0ed82f1053607940d981ef05ca0c3c0ce82dd04020c640c983210312084c0bf821905ae087c1978293066a)) (q (ReplayFast.packedGroup 1 0x2400a8003001e001c009801107b60d7c1ef83e307ce129c254852d089a005c146803f04ae095433481590582059c22986650472093412782530cc2) (ReplayFast.packedGroup 0 0x334814702860502334c0010016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x4000000000000002000080015000040081000090000020040000010182000260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002000080015000040081000090000020040000010182000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x95411b82310ce6051414885d9059e12cc25b84c3099613cc0ba82a705520ab432b817d0672061c0c8819b05c606c40dd81c5039e07640f181ed061a07fc18f8211064e087c19a8669055e198c110832904260c84100830f03de07940ed81d1038e06f40d982e5033a064c0c4817f02ee0b440b482c3051a0d6c33c46698002002c00480150006003c00883d9069a0d3c296852907de10dc00d8021001a0a2c14b825b0ce605140a384530cea06fc0da82e7033e06540c581810b1e1574334866b0aaa0a2432c82b90a9e0afc2f3815d02c605a416882d90cca0a4c13184290c1610ac30446698ce60524137813f078a19a233cc00100120054001800f06960d341af852b091a00cc1518673028e198c19e8221046a0ca411c8213047a0c842d18201062e09e41be836f061e0a940f781e50602076c14f81d10ab218bc17a84a3053519a6000800b00120054001800f000a00441ec834f06be14ac29483ef086e12342268017005a00dc14582970546095c33981470b1e157433484290bea17e420b827d0a26146414d82f505ee07440de81db0366079417281ef033a0c3c0c9820103120c840bf821302ee0ca41688221066205a419b82ab02c608bc1c9838f02ba08d415f82390572093c14485c904e61792334c0010016002400a8003001e001c009800500220f641a7835f098a14b4295852907de10dc246844d08aa005c00f803305160a5c15182570ce6051c2298675037e06d4173819f032a062c0c0829305ae0b640bf82d1031205a40c98163033a057417282bf03660ae40de8289038e0bdc20a85df0bca074414d840b09a2076c17e849909c211dc32c81e5053a191c13c863303de181c285830f04be194c18c85f3054a140c29083c10c6a17ba33bc0010016002400a8003001e00441eb83d907b60d2c1a6834f06be14ac29483ef086e12342268017003e00b4143828b052e0a8c0a78151057605640af816504ae19d420983f708b20a4414c82cd05e206cc172867705260b54334817d02ce061c0b0819102b6066c16e82bd05c60adc0d8828905de17940e382f704e6074414d81db05fa126423b81e5053a07bc183830f06320a941be83c10b46012402b805300ce010c03085c50b7e0f541e9836706d60dec150847d08fe176c216825f0b5a0a5233bc011089a005c12b8673028e10a420c85f48cc300040058009002a000c007800700260014008834b069a129c25484c50a5a10dc24680330ce605140a384530416198432f821305520fdc22c82190652199c31f821f04420ab432b85570ab60cd419b8663045e0abc11a858f0472196411e82790cde0a341ad85a28cdf00040058003001e0f5c1ec83ef050e0a2c0a781510576056433981470cea0b040b386690cde1064149467580120054001800f000e004c008835f094e12a4296852b091a113422a802500660a8c01f826704aa08dc1188673028e114c0e481d303ba079c0f883110406082c3308213055208641948667043e08841568335066e198c19c822f055e088c1a2850906560ac430882150b1e157406c8101041a0c8c06f8111040a0a9c06580cd01a203cc1898557097207cc32c81e904f2077c0ea82f90536145c32886410a1e142c25d86328ce7050c0a0466f8002002c00480150006003c003801300220f6c1af84a7095214b4295848d089a11540128033054600fc1338255046e08c4229866f052219c414986730392074c0ee81e703e20c44101820b0cc2084c15482190652199c10f8221055a0cd419b8663067208bc1578223068a142419582b10c2208542c7855d01b20404106832301be044410282a70196033406880f30626155c25c81f30cb207a413c81df03aa0be414d85170ca21904287850b097618ca339c0010016002400a8003001e0f5c1ec852907de10dc143828b052e06fc33481b5050a0b9c0a6819f056a06540a9818b057a06040ad82d905860b440b446718022113422a8017004a095c1338429089e17d430880e502220402337c0010016002400a8003001e0f5c1ec852b07de1234143828b05460fdc142865f029a080c15a831102a607c415e81e702b6077416181d302d207240b7866d8002002c00480150006003c00980110a5210dc2268455002e009414b825704ce12ac256845d05320bc40d982e5033a064c0c4817f05ae0a4c22785f50c22039408881008cd700441a7844d002e095c23284150bbd19a6000800b00120054001800f07b614a421b829707ee11641488299059e0bc416b81b302fe0b940c4819d0325199e0048015000e004c296803f04aa159c27a82b1054e0d14191822f042a08a4111832a8ccb0044226801704ae05dc16c817f0526062421481930bea0b7c21782948cc7002400a8007002612a4296803f04aa08dc19f833d066e0d1415685670561197e0038013094e12a401f8255046e08c410582130cc20aa432f84c109e20a9c156832306720854111832a8cc3002400a8007002612a4296803f04aa159427b84cd05620ab41538345064608bc10a83370442086a32fc00b00120054001800f000e004c00884a90a5a0fbc2268455004a003401f826704aa08dc1948221044e197c2ec8079017602a43088509055e0cf419f8345066e0ac42b382ac8cbf001c00984a9007e095411b8231098613cc15382ad06460ce410a82230655) (ReplayFast.packedGroup 4 0xca411a8345042608e41588321047a0a9c2d1855704f20df4152858d0c2a196406c80df01a119d6000800b00120054001800f000e004c00883d707b20f6c25384a90a5614a41f78437091a0a1c1458297054600fc12a82370ce6051c2298675050a197c0a68203056a0c440a981f1057a079c0ad81dd02c2074c0b3816d0cd2142422782af05260cfc16a817d030e06440cd82e3036219b414882cf05ae05fc0c48193033a0b940d981bd05e2071c14c81d10986132c27981db054e0aa415681e5066e07bc110830f0652080410983208cdb00040058009002a000c00780070026129c254852b091a0a8c26084c909e2117415382a9055a0a6419b82ef0442071c19481d10426076c19081e504020c3c0f746698002002c00480150006003c003801300220f641a7835f098a14a41f78437089a115400b802500720a2c14b825704ce19cc0a384530cea184405480d90202047c05d80df0222049403c8081010602140438091012a026405f80c30192032c06880e501e6045433484ad095e132422e866d0ce20a640b7829302d20b540b1817d02ba061c15f81910572066c14482e3082a17940d8860705de09fc17b829b09c211dc32346698002002c00480150006003c0038013000a0f6c25384a90a5614a41f78437091a003414b82a3007e)) (q (ReplayFast.packedGroup 3 0xa5c151814f02a20aec0ac815f02ca00fc12a82370ce605140a3867507ee11641488299059a142427d844f055e0a4c19f82d502fa061c0c8819b05c606c417781c703a2076c0f281ef061e080410482110cd20aa432f83190416199c10982ad06520cdc1104669801200540038013095214b401f82550aca13dc26682b1055a0a9c1a28321067a084c19a821f0431197e0048015000e004c254852d007e0954193821f0cbe0ab42b384f505620a9c1a28321067a084c11382210651197e0008009002a0014008834b069a14b42268455004a00cc01f826704aa19cc0a2814708a619d4337828d06b60cdc19a8221067a) (q (ReplayFast.packedGroup 2 0xc0078005002214ac246844d08aa009415182670ce605140a384530cea19bc146835b0cd2184405480d90202047c05d80df0222049403d80930132034407281150cc2080c18881f103ce07740e986768cd300040058009002a000c007800700260f5c1ec83db094e12a4295852907de10dc24682870516) (ReplayFast.packedGroup 0 0x9002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x4000000000000002000080019000040081000090000020040000010142000260 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002000080019000040081000090000020040000010142000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183ed001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x64c0de819d03660b92337c0010016002400a83d707b614a4143867f02da0b540be81870322066c0d281af0ce20a5c17181b10cde07c40f381dd03a607240df81b505ce067c0ca818b03020b64335829908b211741428291029a0b4415a8153057a056c33a81608cd7000400583db054a0bbc17881c70366074417281db033a07940c981ef031207dc0bf831705ae19ac16782908cdf002400a800f000e004c00884a7095214b4295844d004a0a9401f826704aa19dc0a3845303f20c6410582130432087c332866f054617b4188807f063602ec10680a9042a184c10d82210cc60abc2c782b1068a08bc114833704460ab419584f7055119be0048015000e004c25384a90a5a00fc12a85630a9214fc15882ad05520d14194822f066e0882335c009002a001c00984a7095214b429582a5007e095411b82310982132427882a705520ab419083390426088c194832b0442085419b8323045e0c641a2830f0562158c15146718002002c00480150006003c003801307b6129c254852d0a560a9401f82550ac2151c29e848f05620ab415482a3068a08bc19b82210652084c1058319061e07bc0f281db03a2071c33881b1034e06740c9818902fe0b5c167829109821174153829906420bb418b81c5061a073c0f681e303b119c60038013054a06ec17781c50532073c26181d9054e078c19081ed062e0c3233ec0010016002400a8003001e001c009801107ae0f6c1af84a7095214b4295844d002e009414382a5007e095c1338255046e08c433b814708a610a433e84b3096a130c26584f308b2117415382a9055a0a141488339029a0b3411182b502e60cac0a9817b042a0af40c2832302b6063c18c8161033207e40b381a303e20b3c0d681e702ea19c40ee817d0386074c0c381cd0322075c0cd81e103d619ac2998561091e10dc30882b1054619d4080834506160c3c1688111062a07bc0bb80e5063e07940bf85f90422076c0c4832703a2064c10f819d066a069c19e81b1055e06ec28982f5053519ae00480150006003c008835f0a5614a42268017004a0a9412b82670cee051c229829705c606c40dd81c5039e07640f181ed03ea0c5418f8211064e087c19a822d0cd61154246861105460404186830f02220c5c0f780e5064207942fc821303b60ca40e8822105ea198c14d8513055d19ae004801500220d7c295844d002e095c33585f90cea0b440bb817f0312064c0ce82e5036606f40e382f703a20a6c0ed851303ca0abc0f7866f061e0a8a33ac003001e05a416482c3051e0f7c146466b801200540078007000a00441af835106ae14b4226801700460094016803d054a00fc12b826704aa19dc0a384530146039409980bb022204f403f8101025e19ac2f686130c220ac4337828304ca115c1a28343055e08bc11c8589066e090c1278221065e0ca4155821307920e4c190831703ee07bc0f281db03a2071c17a81bd053606cc28982e50c3e0b7413982950ba20f2c1c485ac8cfb00040058009002a003c003801300220f6c1a6835f094e12a42968529089a005c00d8025005e0034152803f04ae096c13382550cee051c22982990cfa0a4433a86790cf60b34308817308aa14cc0bd86670cd617b414b818505520ac429c85490a6e063c1a282ad0ce6066411782e1066e06bc11082ed0652071410981cf0416076418c81e303f207b40f881f503ce0c540ee81d30cfe0b3c0ba817d030e06440cd82e303620bbc33682f704220a6c33784c7055e17e428f80d701be02fc06180c90c16179c13a850b097a18ba33fc003001e059c16382c1051e0f7c146467d8002002c00480150006003c003801300220f5c25384a90a5a14a42268017004a0a1c152803f04ae099c12a8677028e114c25684c1099213c41fb85f5054e0aa41568285014603940a680bb02220ad403f810102a6184415e84550a66056c335829702c20ac41a2822f066e0884194821306420c5c0fb81ef03ca076c0e881c705de06c4171819b0322061c0be817502de05a416482c3051e0f7c146467b801600442268017001a095c05481010176044403c80e50bb210642fa46798016005400780130022113400b800d04ae19dc0a281470a62152c21586790bea10bc20c86090bb2047409281128cf30044226802504ce19dc0a384530146039405d8111010e040430484570c2119de0a181408ceb002c008844d002e003412b807f01f202ec08880a301c217d420c85d88ce7002c0038013002213142268017001a095c31f8093026e02ec09e80a3024e17d420c85d88ccf002c00380130022113400b800d04ae1324333807f01f202ec08880a301c217d420c85d88ce3000400583db03720bac0d78299034a11740cd829103220b3c0c3817d02e919be0048015000e004c25384a90a5a00fc12a85630a9214fc15882ad05520d14193833d066a087a336c00700260a94104831f062e0a9c0fb84c303de0a640f282ef03b607440e3466b8012005400785630ac217b2334c663044d199e0048015001e14fc29e85ec8ccb001c00984a70952089c19a8221055a0ca427b82a88cc7002400a8007002612a4296803f04aa08dc19e833f068a0cdc158856705591986008844d004a099c309860b01b2037c061465f8002002c004801500060f5c1ec834f0a5614a401282670b42169c02080530095) (ReplayFast.packedGroup 5 0xb8c0c3819b0321198e00480150006003c0038013094e14ac1528677028e19f4284844f055e0a4c33482210cca05640af81650cce0aa4194821304160c6416682cf05aa19fc0be848d030e0a8c0c8830f033607bc17181e50362076c17781d1038d199e000800b00120054003801307b614ac29482a50cee051c33e8509089e0abc14986690442086c10a866502b2057c0b2853f0a7a132c26484cd05460a5c14c8291054e0b3419182d5063205f4187818703de06440f2819b03b60b8c0e881b1038e0bba332c00100160f5c1ec8287029e05440aa82bb02a60a2c15a83dd029a0a1233ec0010016002400a8003001e001c00983d707b6129c254852d0a5614a414382a5007e095433e83eb084a0fbc21a848b07f2116c1ee829705460a4414c8285029a0ad40a9815502b2057c33f82cf02ea05f40c3819103360b8c0d882ef038e07440ed81e503de0c3c18c820b0426086410f86650cce0aa42b284f7099a0ac415682a7068a0c8c1178215066e088410d4667801200540038013002212a4296803f04aa08dc1188677028e114c3338329055a088419c8663066e088c157822f06560d1410a82b10646163c2ae82a70972198233ec0010016002400a8003001e001c009801107ae0f6425384a90a5614a42268025050e0a940a78151007e099c12a8237046219dc0a3845305160aec0ac815f02ca19f4149866f08aa0fb421b848d0c22197c14b82a301520364080836d0176037c08880930132032c06680d101e619ec26484f108ba0fdc15482ad05320a1419c814d04460ad41958153042a0af4106815b06360584188816703e205b40f382d503ba05f40e9818703920644335819b03620b8a33dc0010016002400a800700260f6c25384a90a5a0a9401f825505220b3416a817d030e06440cd82e3036219e414c82ef038e07440ed81e503de0c3c18c820b0426086410f86650cf60aa42b284f7099a0ac415682a7068a0c8c1178215066e088410d467b801200540038013095214b401f82550652088433182af0cce0ab433d83370aca08bc1a282b08ccf002400a8007002614b401f82550ace13d415882a7068a0c8c11782150452088c195467b80120054003801300220d7c25484c50a5a0a9401f8255046e08c433b814708a60ab432b863f0672163c2ae84b90aae088c32c832b042a083418d831103e2079c0ee81d305ee0a6c28b86510c82142c25d86328cf30004005800700260f5c25384a9050e0a9401f8255046e08c426184cb09e6116415382a9055a0a1419c814d04460ad41958153042a0af4191815b06320584187816703de0b3c0f282d703b605fc0e88189038e)) (q (ReplayFast.packedGroup 3 0x6bc0be81a5030e066c0c846698002002c00480150006003c003801307ae0f641ed84a70a560a1c1528677028e19f4284844f055e0a4c33482210cce0aa4194821304160c640fc81f103ce07740e981c9037e06d4173819f032a062c0c082d90cc60a6422c845b08ba0a141458291029a19e416882b50546054c24682bd02b619d40b046638002002c003801307ae0f641ed84a7050e0a9433b81470cfa142422782af052619a4110866705520ca4109820b063207e40f881e703ba074c0e482f103660b940ce8193031205fc16b866305220fdc1fc82850516053415a8153057a056c0b0816702da19ac16a81b102fa) (ReplayFast.packedGroup 1 0x2400a8003001e14a433b81470cfa113c149866502b2057c3348297086e19fc0b6867105aa)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x4000000100000002000080011000040081000091000020040000010202000260 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000100000002000080011000040081000091000020040000010202000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xb940fc81b303e20bc40f381c903ba074a334c0010016002400a800f00220f5c1ec837306e20dd42958529089a005c12b8663028e114c151831103e2079c0ee81d303920bc40d981a9033e06540c581810cd20a3c32e82cb0a6605c430882d902020a4c08880e50be919a600480150006003c00883750a52113400b82570cc6051c2298455086e184414b810105ca04440ce80e5032617d40c4829302fe0b5a333c0010016002400a8007002600441eb83d907b60dcc1b883750a5614a4226800d0cbe0854331814708a60a4416786670a8a14fc29e84cb099a150415182970cba0a6415384550646184410180a9062202ec0f88079010a079c2ec81dd0826074c30381c908320bc414981b305ae0b940bf819d03260622333c0010016001c009800500220f5c1a78371094e13142268017050e0a340a782570cbe085433181470cca0aa433384290972101c14982a70646080c0fd81f303d2077c0ea81cb038206dc33582c302b60af40a982b7056a0a240a6828508b2104431f85df012602ec04e466b80120054001800f0a5614a40b482d105b206040c58195033e06a40d981bd038e07440ed81e503de19ac1518669062210dc0f8829703ce0b9c0ee81b503a607240df466b80120054001800f06e614a4246848f051e0a5c16582e905a6068416d8197031a060a333c0010016002400a800f000e004c00883d707b20dcc1b88375095214b42958529089a008c01e8287051a00fc12a8663028e114c33282ad0cce0a3c16482d102ee05fc0c48193033a19ac30986110506099422b8533052e1974172853b0ac614d40d982b1068a08bc19b82210652084c105820303f607cc0f481df03aa19b4142814d056a054c15e815b05860b2c16981790302062c0ca819f05ce19bc0da8299037e130c0e482a703a60c840ee820103ce07e40f8466d8002002c00480150006001c00883d707b20d7c1a8835706e60dc42958529089a005c00f82570b420154033805f00ca198c22c82990cde0bc40cf82df03920be40ca829503a60a6c0c583cb0b5a077417f8181070e0e3412f81e705b204fc2eb8309052609bc1e183c10bea0524150829d014611ec23f846901760234314466b8002002c0048015000e004c1eb83d906e60dc4254852d0a5614a401f82550cca0ab405481010176044403c80e50cd6116414c866d05260b640c0818b032a067c0d481b305e207240e981dd03ce07c433782a30cba0c442b082030562082c1a28213045e0ca419b82208cdf002400a8003001e001c00984a90a5a14a401f82550cca0ab42b1848f05620a5c1a282e7045e06d419b82f30442072c19481d50426077c10581e9040607ec0f9466d8022113400b8257083217d2335c0010016002400a8003001e001c009801107ae0d7c1b884a90a5a14a42268017001a0a1c146803f04ae095432f82150cca0ab414285d9029a130c15a82a702a60c8c15e820302b607ec16181f3059607a416981df02f207540c081cb031607040ca81b7033e06a40d981bd038e07440ed81e503de07dc0ff831f04220c9c10f83350cd2158c24782b1052e0d1417482e7067a06840da82af032e06fc0c682f903060a6c16d82930a2617e2334c0010016002400a800700260f5c1ec837306e212a4296852b0a5200fc12a8665055a0a8c32e830f0ac208041588321068a084c1178329066e0882333c0010016002400a8003001e001c009801107ae0d7c1b88375095214ac294844d002e0034143828d007e095c12a82370cbe085410682050cc6051c2298665055a115421b848d0c220a5c15180a90202047c18980bb022204940f98079010a0254072811503d2077c0ea81cb0cce0a142ec814d09860ad4153815306460af4101815b06220b0c0f8816903ce0b440ee817703a605fc0e48189037e064c0da819d05ce0b940cf81b3032a06f40c581c705ee06040e8829b05b2076c14981e50bf2144c0f782af061e0cfc10083370642088419482128ccf00040058009002a000c00883d707b20d3c1a8835706e60dc42958529089a005c00f8287051a053c12b85a100aa019c02f86630826116414c82f3036a0b9c0cf8195031606043338419085a097c14982d705b205fc168818902d2064c16182df02b60a5415e83cb0b5a0adc1dd8289027e177c13784650291199e000800b000e004c002801107ae0d3c1af8371098a113400b8287051a053c12b85f505260b5c16c817f05a206240b48193058606740ad82e5057a06cc15b82f105120be42ef85e50536102c27084770bfa181c1e286468ccb00040058009002a001c009801107ae0f641ed837306e20dd42958529089a005c143828d029e054412b865f042a198c0a384530a92151c27984f109ea0a8c14b829905220a9c1918203062207c40f381dd03a6072417881b305ca06740c9818902fe05dc16881690cc20b0c145865d02b60aec15e845502b2054c16082b502ce0534167828505ae0a4c20c8429089e17d430880e502220402331c14302811986000800b0006003c1eb837306e20a1c14683ef07ba0a3c14282c9029a0b0415a815902aa054a32fc009002a001c00984a7095214b401f82550436088432f82ad0ace13dc15882a9068a0cac11782290445197e0048015000e004c253852d007e095411b823106720cdc111822f06560d1415485650561) (ReplayFast.packedGroup 4 0x80c19a8311043e07c410c81e70426077433681d3039119ae000800b000e004c1eb83db06e20a1c14683290426082c101831103e2079c0ee81d3039219b414c84c308b2117415382850522053433582b50586054c0ad82bc8cdb0004005800700260f6c17782f1038e06cc0e882e503b606740f2819303de0624187817f04020b5c19082cf054e1304148466980120054001800f000e004c1b984a7095214b4295803f04aa1994156828f059205bc16b817f0312064c0ce81a7036206ec0e281cf03b2078c0f686690ac214f424782b105520a8c1a2830d067a07fc19a821f064e0844104831f04020a9c18784c303de0a640f282ef03b607440e346698002002c0048015000e004c1eb83d906e60dc425384a90a5a14ac294803f04aa199415682970cba0b942b1853f03660ac415481bd068a071c19e81d1066a076c10f81e5064e07bc10881f7041207fc100831f03f20a9c0f884c303ce0a640ee82f103a60722333c0010016002400a8003001e001c00983d706e60dc425384a90a5a14a4143828d007e095432f82150cca0ab433384ab095a1304264845d07ee0a9c1548299050a0c8c0a68203056a054c15e815b058605a40b786690ac6123424782b1051e0a5c1a282cb045e05c419b8177044205fc19481890426064c190819d0402)) (q (ReplayFast.packedGroup 3 0x6240ef819303aa06740e582e505e606cc0da82f105ce072417c819f03a60a6c0ca81dd0316079c0c081f105b20c4414982030852113c105832304260a9c26684c7055217e419480a301ca088405d8111066e0264080833f0cae184c2c782ae8ccf00040058009002a000c007800700260f5c1ec8371094e12a4296852b0a520a1c146814f02a200fc12a82370cbe085410682050cc6051c33282ad05160aec0ac82c102ce05b43338509089e0abc149833f05aa0cdc0be8221030e06440cd8669086e123414b82a305c60c4c0d881f303d2077c0ea81cb038206dc33582a90aca132c26682b105320a9c1a28323067a) (q (ReplayFast.packedGroup 1 0x14a42268017007e095c12a82370cbe085410682050cc6051c2298665055a199c21a848b07f2116c330829705460a4414c82d1062605dc0f9817f03d2) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c00883db06be0dd425384a90a56))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x4000000000000002000080011000040081000092000000040000010202000260 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002000080011000040081000092000000040000010202000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x1874082811101d11a06000800b000e004c00883d7089a0094143826705320bcc0da82e7033e06540c581810d0212b426083f7054e0a14190814d04020ad40fc815303e20af40f3815b03ba05840e9866b039205bc1788175036605f41728187033a06440c9819b03120b8c0bf81b105ae0bbc14981c7089e19c40e880e503b604440f2810103de184c0fb858703fe0abc18f833d04220cd410f83268d030004005801107ae0f6c1a7835f089a005c0068287029e095c14882cf02ea05f40c3819103360b8c0d882ef038e07440ed81e503de07dc0ff86810b0e0abc19e8335043e0c9c1088209063e080415381f9097207c40f381dd03a6072417b82f1053606cc172819d032606240bf817705ae0b44149844f098e17e405180e50176044403c80f70bb219ec14482b7057a056c33581608d030004005801107ae0d3c2268025001a0a1c0a782670c7202bc09081310176049409e8079022a04d42ec86130cf6113c1448293056e0b6415e82d102b619ac0b046678002002c00480150006003c003801307ae0f6c254852d0a5614a4143803f04aa0a8c18981f303d2077c0ea81cb0cce16342c382b1055e0d1419e822704420ca4109820b04060c440f881e703ba074c0e4867f086a0fe422d83dd052e0a4414c8285029a0ad40a9815502b2057c33482cf02ea05f40c3819103360b8c0d882ef038e07440ed81e503de0c3c100820906420844153832709ea087c19a82ac8cff0004005800700260f5c1ec84a9050e053c0a8828b057605640af86690cfa0a6417881b30cfe130427883f7054e0ab41428335029a087c15a832702a6084415e831f02b607fc0b0830d0cd607b40b781e302ea07640be81cf030e07140c882ed033606bc0d2467f8002002c0048015001e001c009801107b60d7c254844d002e009412b826705220b3c0ba817d030e06440cd81a5035e0bb40e281cf03b2078c0f6830d03fe19b42998547055a0cd410f83270422082418f8201054e0c3c25c81ef03ca076c0e881c705ea0bbc14d81b1034e06740c9818902fe0b5c149844f098e18442fc810102220392336c00b001200540078529001a0a5c2f682e500fe03e40ce80bb0222064c05180e1031217640bf82d705261064338467d8002002c003801307ae0f6c2548287098613cc22c845d054e0ab41428291066a053410f82b5064e054c10882bd063e056c0ff81610cd60c3416881ed02ee078c0bf81d90312073c0c981c5033a06ec0d881a68ccf00040058009002a003c003801300220f5c1ec83db095214a42268025050e053c0a882670cce0a2c15d815902be19a433e84b3096a130c279845908ba0a9c156828505220c8c0a68203056a0c440a981f1057a079c0ad81dd02c219ac0e982d1039205dc0df817f036a06240c9819d034e06c40dd81c5039e07640f181ed061a07fc18f8211064e087c19a866d0c2a184c299844f052e0a4c17382d9033e06040ca818a8cfb00040058009002a003c003801300220f5c1ed834f095214b42268025001a0a1c0a7803f04ce095414c867905220b3c33b85330ac2151c30a82b1055a02a4080811f068a02ec0888125045e01e40728115066e176411083290426082c101831103e2079c0ee81d303920bc40d981a9033e06540c581810cf60a2415b82bd02b6058433582d105b20a4c20c86708cf700441a7844d002e095c20885e48cf300040058009002a003c003801300220f5c254852d089a0094143803f04ce095425684c109e20fdc15382ad050a053415a8153057a056c0b0866b02de19dc29985610c2a0ac40808345022208bc07283370ce20884149832905ae084c0bf8321031208040c9830f033a07bc0d381e50362076c17781d1038d19de0048015001e0044294844d004a099c14b85ed0ce601fc30980bb015119d600580070026004426284b9095618fa333c0010016002400a8003001e001400883d707b60d3c294844d002e0094143825704ce109421a83f908b60f7414b829105320a14179814d036a0ad41738153033e05540ca81590316057c3348181059e19cc30980a901b2047c05d80df024a01fc0498099018604543308429080e0a4c2f182d905120b4415c815702b619ac0b046618cce1982339c509089e0abc14982d702fe06240c9819d05ca06cc17881c903a607740f381f10622080c10582130652088433182268ce30044226801704ae10a422785f48cdf0004005801300220f5c1ed834b069e113400b800d050e053c12b82890bba0adc15e815b0cd619bc14882d105b20a4c214844f0bf217ec26d86448cdf002c00380130022113425584c10c8a17ea336c009002a003c1af852d002e00fc12b82550152040405d811100fe03a42f6856105620d14117833d066e0abc110832904260c84100830f03de07940ed81d105ea0a6c287861c8cd7000c007816905920b0c14783df051919a6001800f02ce0b1c160828f07be0a32330c001001600540078007002613142f6865707d60fe4330855b0c7d199e0058009002a003c009854d0a8e152c2f683eb0c1519960048015000e004c254852d007e095411b823104520ce411782ad068a159c1584663801200540038013095214b401f8255046e0cfc19e8337068a0ab42b382b08cc30044226802504ce184c30580d901be030a32fc35106ae00841e582630b59) (q (ReplayFast.packedGroup 6 0x5d40da817d05ce061c0cf8191032a066c0c582e3030206c40dd81c5039e07640f181ed061a07fc18f8211064e087c19a866b052610a422786710bf210bc13e8675037a06cc172819d032606240bf817705a205a40b1815d057e0ae414484150bbe179420584d1093e1264271829b0c860bd42ae81d10cb20bf42a9829d0bce0f1c30586470c12180c2158261028a050a33ac35f038e0bdc0e8829b03b6144c0f282af03de198c187822104020ca410983208cd700441a7835f089a005c12b82d705b205fc168818902d2064c0b1819d02ba0b9415f81b3057206f414482f7082a0a6c24c85e48cef00040058015000e004c00883d707b61134012828704ce163433f822704420ca4109866104020c3c0f781e503b607440e381bd03660b940ce8193031205fc33b84f308b2117432b8285052202640a680bb056a02a40a98611057a113c0ad829302c20b5c16781668cef00040058015000e004c1eb828705320bbc0d882e3033606440c3817d0cf212b427883f70cae0a1404c814d01760ad405181530ce20af4149815b05aa05840b681668cf30004005801107b61134012800d04ce0a4416682d50526113c30880a9020202ec088807901ca176420c86708cc3001c00984a904120c8410882a7064e13d410f833505591a060058011089a009400682670ce60b5c30882930152040405d811100f203942ec84190ce1199e000800b00120054001800f000e004c1eb83db095214ac29482870cce1a04212843509160fe422d83dd052e0a8c1488299050a053415a815302aa05640af8669059e05d4339817d030e06440cd82e303620bbc0e381d103b607940f7830f040208241088327043e19f4330867f044e0cd411082ad065213d41098321054d1986008844d004a099c30980a901b202ec06f807f0126026406186608cfb004421484b905260a9c16b832302fe080c0c48311032607c40ce81e705ca07740d981d303920bc2340c0010016002400a8003001e001c009801107ae0f641af84a90a5a14a42268025050e053c0a8803f04ce095414582bb02b2057c3348681053219f433f86790a7214ec2b18549091e0ac41568297068a08bc19e8337055e088428483290c26084c0548101026a082c05d8111027a080c03c80e5026207ec31d81f30a1e07a414d81df03aa0be417881b305ca06740c9818902fe19dc25683f70ce20a14149814d05ae0ad40b78153057a056c33581608cef000400583db001a0a442ec82cf05ae0a4c20c86708cf300040058009002a003c003801300220f6c1a6835f09521314296852b089a006c012800d007e096c1338255054619e414882cf0cee14cc2b085470a62185415882ad0152036408083450176037c088822f067a024c05f80c301e60cdc157863f0cea0884284851f0652182c10985e70416144410186510622145428b81f105260a6c0f382d703ba05fc0e9818905ee064c177819d0362069a33fc009002a14b401f82550b1a161c15882af068a0cf233ec009002a14ac11382210652084c10582030cfa0a8c188867f03e207240f381dd03a519f6000800b00120054001800f000e004c1eb83db095214a41438549091e0ab414b8335043e0c9c1088209040207e40f881e703ba074c0e482f103660b940ce8193031205fc0bb867d052213041fb82a7050a0c7c0a681ff056a07dc0a981ef057a07940ad81db02c2074433581c702de0bbc0ba81b102fa0b8c0c3819b032119f6000800b07ae0d3c1af8287029e0b3c168817502fa061c0c8819b05c606c417782f70536126414482b7057a056c33581608d0300040058009002a000c007800700260f5c1ed84a90a5a14ac2948287007e095426184f308b2117415382ad050a0a44191814d04060ad40a982bd02b6058433582d102ee05fc0c48193033a069c0d881bb038a073c0ec81e303da1a042c6858705620abc1a2833d066a19f410f82a3064e123c1088297063e0b940ff81b303ee06f40f781c703ca076c0e8468180120054007800500220d7c296852b089a009401f826704aa1a041518311061a07c40ff81e7063e077410881d3064e07240df81b50d0614cc2b0852f0c2a0ac406c8101068a037c088822f017a030406780e5066e0884197832904260c84100830f03de07940ed81d1038e0bd40de829b03661274272849903520aac0cf8393032a19bc0c581808d07002400a800f002214a4226802504ce0a5c2f682e700fe067c05d81950152062c3098181089e0b64149468180120054001800f00220d7c2968529089a009401f826704aa14e429d8563091e0ac414b834505ca08bc0d98337037a08840e3832903a2084c0ed832103ca08040f781f903ee07c40ff81e7063e077410881d3064e0bdc10f829b066a128419e863b055e04c4284813d026a184a333c0010016002400a8003001e001c00983d707b20f6c1af84a90a5a14a400b8287029e054401f825704aa199c29c853b0ac61524245848f05620ab41458297068a0aec1178159066e057c33482210652084c105820303f607cc0f481df03aa072c34084b3096a130c22c845d054e0a141488321029a080415a81f902a607c415e81e702b607740b081d30cd60b440bb817f0312064c0ce82e5036606f40e382f703a20a6c0ed81e503de07dc0ff831f04220c9c10f8335067a0abc2c3850f0c72) (ReplayFast.packedGroup 4 0x7cc0af81e902ca077c0ea86770c2a02a406c8101023e02ec06f8111024a01e40408085010e025404c80bf0186034407280ef01e6045433582990cf612b426083f70ce20a9c14282930646053410182b50622054c0f882bd03ce056c0ee816103a6059c0e4816d05e20b540d9817d05ca061c0ce81910326066c0c482e302fe06c416b82ef02de0bdc0b4829b02c6057415f82b90512105424c85e48cf7000400583d707b60d3c0068287029e0a4433c85d902fa104c0c3819103360b8c0d882ef038e07440ed81e503de0c3c100867b05120adc15e815b02c2059c1678681044e19841108329042519ee0058009002a001c009800500220d3c1af84c50a5a113400b82570bbe19ec20584d1093e1264271829b05ee074c0ee82ff03ce0a740f883c70622191c101860706460ff415385ef09ea129432b855b0cb11a0600a800700260d7c340867302fe06240c9819d05ca06cc17881c905f2074c14d81dd03ce07c4188820304160c8c10982a7065213d411086570cc6156c157850f0a2e1942335c0010016002400a80070026001400883d707b60d341a7835f09521314296844d002e006c01b800d050e095c12d84c309e6116422e82a7055a195c14282910646053410182b50622054c0f882bd03ce056c0ee816103a6059c0e482cf037e))) (q (q (ReplayFast.packedGroup 3 0x7940f7830f04020c841098219043e0cd433f833d0c260abc0808513022203942fc46798002002c1eb83d9050e053c0a8828b057605640af81650cf219a433682ce8cf3002c008844d003e0094006826708aa19e40be81870322066c16e82e303620bbc0e381d103b607940f7830f04020c841098219043e0cd4116867f0686185411c80a9048602ec03c80850bb2104c301860704be10b414a83bb0cbd1996000800b00120054001800f000e004c00883d707b20d3c1af84a70a5614a42268017004a0a1c0a7815104ae099c332822305520cac10a820d040a199c22a83ed07de10dc246828b052e0a8c15d831302b2) (ReplayFast.packedGroup 2 0x14fc29e84f709961324266854105620a8c14b82ad05320a441538345045e0cdc110821b042a0c8c101831103e2079c0ee81d303920bc40d982e5033a064c0c4817f0cf20fbc1ee8285029a0ad40a9815502b2057c33482cf02ea19f416b817d0526061c227819103360b8c0d882ef038e0bdc0e8829b03b6)) (q (ReplayFast.packedGroup 1 0x51c0a181408ccb00040058009002a000c0078007002600441eb83db06be12a4296852b0a52113400b8025050e00fc12b826704aa114c33285450aca) (ReplayFast.packedGroup 0 0xcca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x4000000200000002000080011000040081000091000020040000010202000260 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000200000002000080011000040081000091000020040000010202000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3504f5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x200000000000000000000000000000002000000000000000000000000 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x4 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
set_option maxRecDepth 65536 in
private def pr_19 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x15)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_19 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_19).2 = 0x400000000000000000000000000000000 := by rfl
theorem last_19 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_19 ok_19
set_option maxRecDepth 65536 in
private def pr_20 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_20 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_20).2 = 0x4 := by rfl
theorem last_20 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_20 ok_20
set_option maxRecDepth 65536 in
private def pr_21 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x195408f81350a4609dc2858125027a0a8414f8115025a0f0c1bf85f10b7e104413985e08cff004426c84bb0c8119f60038013000a00441a6834f06be131422680170036009401e800d04ae096c1338661028a051c22980f701f603fc0808109021e17c430b84110506178433e82f103660b940ce8193031205fc16b8293083219bc05180d7022e02ec06f812500f6021c05f80c3019a048c33f81f903e2079c0ee82fd03a60bdc14d84e108ee131c32d829d0a3e0f1c323860709a6190425e848508e2179c32785db0c16141421586088cff001c0098011098a11343308201063208241528211064e087c1978335045a0cf41a182af0472162412782ab079219e409f860104de191c23c81488cfb0d7c33081c905f2074c14d81dd05fe11d4270847703ce052432d829d03e209bc1e381f9027e080418c8209054a0844193821f065e0cd433c822d049e08e41a14677800e004c26282a70c7e0c840498201017607e405181f10cde079c14981dd05ae074c0bf81c903120bc40c981b305ca067233ac009002a003c0028011069e14ac22680170036009412b825b04ce19840a3845305460c440f881e703ba074c0e482f1036606a40cf81950316060433a8677022203dc07c80fb01fa040408385ed0a6614bc33d86170bf617c426784110bc2160c26b86448cef002400a80070026131429480e501d619bc31f82930a8e0b5c14b817f05ca06240ce81928ceb0054001800f000e004c1eb834f0952006c143828b029e096c27a82ad066e19d429985310a5e19ec33b8411051217c415b80fb057a04440ad80e502c219bc14982d905a205a416482c3051e0f7c146467b8006003c00883d7069e113401282870516053c1338661028e114c2c084950c2e0a2408082b702220af4072815b0cde058414982d905a205a416482c3051e0f7c146467780220d7c2268661028e114c33b829305ae05fc0c48193033a069c0d882ef038e0bdc0e8829b03b607940f7830f04020c6410482a504220c9c10f832f066a08b419e8343055e08e428f8517049e19ec2c482ab079219e409f826f0292136425d85fb0c8203f408880ec8cf700441a6844d00360094006825b04ce19840a384530c2e036408080df022202fc06180f30c16194428585e68cf3001401e82830b120aac1c98391071e173a33bc00700260014008834f06be1314226801700360094016803d04ae096c1338661028e114c20c866f0146035c07280bb01be04440428095018203dc07d81010bfa181c2fd85f10c2e0f142c284cf0bc20a0c323827308ee0a6c17a81d103b607940f7830f040208241088327043e0cbc19a82ab045a0e3c1a185cf049e08e233ac015001e17b432b812b027a04ea339c009002a003c0038013002213142958529089a005c12b8661028e159c2b285630ac20a8c2f68297062201fc07c81f1017604440f380a301d6077431f81d30972072417881b305ca06740c9818902fe0b5c1498419089e17d2338c003001e0f5c143828b029e054415d815902be059c16382c1051e0f7c146466f8022113400b8257083217d2336c009002a003c003801300220d3c262852d089a005c00d8025007e095c12d826704aa08dc330814708a608bc19f8345055e0ac42ae85090b1e159c2b285630ac217b403f80f90176044404e80a1014a02a405b80eb0c2e18fc25c85570bf619642238445027e09bc0a484930aa217842f8466b801200540078007002600441a784a70a5a113400b801b004a00fc12b825b04ce095411b865f044619840a384530416084c33482a90656199410a822f067e0c8c1a282af054e0ac42ae85090972163c2b185610aae17b403f80bb013a028405280a9016e17ec30b8659088e111409f826f0292124c2a885e10be119a60048015000e004c254852d007e09542b284f7099a0ac415682a7068a0c8c1178215066e088410d466380120054001800f000e004c1eb834f094e12a4296852b0a520a1c145814f007e095421e844b092e10dc24683f507e60a2414b82a3056e0af40ad816102ce0b3c0ba817d030e06440cd82e303620bbc0e381d103b607940f7830f0cc6082c109866905260b5c0bf81890326067417281b305e219ac154856509ee133415882ad054e0d14191822f042a0cdc110821a8cd7002400a801106be14b42268025006600fc1338255046e197c1118661028e114c1958665042a08bc19f820d06460d141578205054e0ac42ae8509062612e42c7855703e6185c0f480d903be037c0ea80cb019a034417c8659053609e428b8641097612f431946698012005400380130022129c296844d002e009401f825704ce095411b8661028e114c20c8429089e17d406b80e501be044406081010c2e199c1548665045e0cfc1a282af0b1e0ac2333c015002600442268661028e114c2a185410bf5199600380130952197c111832b065208541108323066e0a9c27a82ac8cc70014008834d06be113400b82570cc205140a3820306320c4415281f1060e079c0ee82fd03a6072417b82f1053606cc172819d032606240bf817705ae0b441498169083210a422782c30bea0a34051835b06fa02ec2d1807b00ae176c033846d08fe018414e82a106ee0f041bd85be8cc3050c0a0465f801200540038013095214b401f8255046e08c41148339045e0ab41a285670561) (ReplayFast.packedGroup 6 0x16042c485f1054a0aac32283c909ae19e42f0860508d6191a33ec0070026001400883db06be113400b802504ae099c330814708a61a0425984b509861174153829106420b441008177061e05fc0f7818903ca064c0ed819d03a2069c0e381b1037a06ec0d981c505ea06a40e7829b033e07640ca81e3031607b40c0830d05b207fc149831f0852113c1088327043e0cd419e82af0a2617e406b80e50266037c088813d0182033c080812f0bf6185c30f84cf0b12135c3224665800e004c260845d054e0a6419082ef0402071c18781d103de07940ed466b80120054007800700260044296844d004a003401f826704aa08dc330814708a6198c105866b0646084c21e82a70cca130c260822f067e17641a282af00f20ac4284858f017602a430b4673801e001c009801107b60d7c254844d002e00fc12b8255046e19840a38681039206fc0da82e7033e06540c5818102f219cc2f6807f0176028c333817f0312064c0ce82e5036606f417881c705ee0a640e8829b098613cc22e81db054e0ab414881e505a207bc16c830f05260804214844f064217e4109851306520abc110833f066d199e009801107b6113400b82570cc2051c340816f02ee0b5c1688293052210a422784ad0be919ce00a800f000e004c00883d707b60d3c2268017004a0a1c145825704ce19840a384530cc60a140a682b50d0205bc21e844b092e0a2415c82bf02ba19cc14c82f103660b940ce8193031205fc0bb82d705a20a4c1488429089e12b425784c909e217d405180d701ca02ec06f81110132030408086570bf6164430b4673800e004c00283db069a12a433081450d02130c279845d054e0ab4148832305a20b4c0bb816b02fe0b140c4828d03260d6c0ce82e5036606f40e381d103b607940f7830f04020c6419082a504260df419485a3044208f419b8239046a08ba340c3d7069e0a1c1458663050a053415a8153057a056c0b081690d02058c225815d05120afc15c467180120054001800f07ae14a4143828b0cc60a140a682b502a60af40ad8161091a123c340829705a20b9c16c819f030206540c5466d80120054296852b007e09540fc831104020a8c190856304260ac41948345044208bc19b467580120054296852b0a5200fc12a82ef038e07440ed81e503de19d4100832104260ca41108337045e0d1415885630ac20a8c14b831105ca07c40d981e705e207740e981c88cc7002400a8007002600441ed84a7095214b42958529007e0954330814707ee116414882990cc619ac10181fb03e607a40ef81d503960bcc0da866d0ce20b3c0ba817d030e06440cd81a5035e0bb433982b1068a199c21484b905260a9c16b817f0312064c0ce81a703620bbc0e381d103b607940f7867504020c84109867b05520ca41108337055a15242a382a3052e0c4417281f10366079c17881dd03a6072233dc009002a14ac294853f0a7a0a8c14b831105ca07c40d981e705e207740e981c88ceb002400a8003001e14ac29481f9061e07c415181e7091e077414b81d305ca072417881b28ccf002400a8003001e001c00984a7095214ac2948661028e199c15486750a12113c1578293067a0b5c113817f044206241948193042606740d381b105de071c0e881db03ca07bc0fb81ff0cee0a9c27a82ad066a087c1938211041208040fc830f03e20a8c0f3848f03ba0a5c0e982e503920bc40d94677801200540038013095214ac190831f0402084418783270546087c2a483350559199e0048015001e14fc29e86670bda029405d807e8ceb002400a8003001e001c00983d7069e129c254852900460a1c145814f055219d42a4848f055a0a5c19b82e705c608840cf81b10652065417782130316071c0c081d103b607940f781f703fe081c1078325043a0ccc33b867b0afe099422b867d092a0a2415b82bd02b6058434082d102ee0b640bf8293031219bc0c980a3022e067405d812505ca025c09181b30cfe0bc415781c9067a074c19a81dd043e079c19381f1042207e410482008d03000c007816905920b0c14783df051919f6001800f07ae0d3c00d82870516053c12d867d051217c415b80fb057a04440ad80e502c219bc14982d905a205a416482c3051e0f7c146467d80220d3c1af844d002e095c208867d032606240bf82d7052619bc05180e5022e02ec0888125012e03dc09185e10cfe0abc19d833d06860cd411c821f065a094c19382110412080418b81f9054a07c40f381dd05fa074c0e482f705e20a6c0d984e108ee0b94155829d05ba0f441e483c1052a0f2c2eb467f800e004c262803b0cc2051c28f85150caa194414085230c9919f6008834f06be113400b82570cc2051c0ce82df05ca0a540d983cb05e2072417c81d30536077417f81e703e207e4100831904120a941088327043e0cbc19a822d067a0d0c15782390a3e145c129867d022203dc2f084e108ee0aac14e83d107920f042eb467d800e004c26280f101e6195432885230c9919ee008834f06be113400b801b004a00b4018825704b6099c330814708a619ec33e811101ca03b4079866f05260b5c0bf81890326067417281b305e2072417c81d3053607740f3830503e20c240fc8201063208241528211064e087c1978335045a0cf41a182af0472147c28b824d049e19fc0a4826f027e0f1433c86170ca2)) (q (ReplayFast.packedGroup 5 0x197c1118661028e198c340816f02ea05f40c3819103360cac10a866b040607ec0f981e903be07540e5867d052e0b8c0d88673054614e429d85630a9214fc24682b1055a0d14117833704420ca4109866d0986130425c82990522176417982d100f206d40bb80bb0ce205fc05182930312113c0c985f9033a131c172829b03660be4178466d8026001400883db06be11340118025006a099c330814708a61a040b7817502fa061c0c882a70cda0c840f881e703ba074c0e481bf036a199414884ab095e117414c82ef0cea071c17b819d05ba074414d819303b60bf40c481e502fe07bc16b866703ee0a4c05180d701ca04cc0ff8317089e02ec06f8111027a0c7c33b808b0182033c07b80fb020204140978211045a0cf42fd832706860abc267832f0472144c12782530cf2185c1328457052a0f2c337827b0a1e18f426b84e50c8919be008834f089a005c00d825704b617c4152866f0bc2135c27086448cdf0044330846b087e0a7409f83c7078209bc2eb814907a213b41554679800e004c008834f06be13142268017003600f412b825b0cc60a0c2c085890be20a94155864507920e4426a84d70ba21784311861f071611ac286861a8ccb004c008835f089a005c016803104ae19840a3868105a219c40bb829302fe10a4227818903260674172867503660a640de84b3096a071c17b81d10536076c0f2830303de0c1c0fb81ff062e19dc116833d06860abc11c8513049a17e4099813d025e187c3108273094209dc286850b054a0a8414f83c306fe16fa339c009002a001c00983db095214b401f82550d020c440f881e703ba074c0e486730ac6152415882ad068a08bc19b82210652084c332829105a205dc0bf81890326067417281b3037a0bc40e3829903a2130c0ed82a703ca0c840f78201061d19f600480150006003c003801300220f6c254852d0a56113400b800d007e095c12a8661028e114c331868102de05d40be81870322066c0d281af0a6615842a3853d091e10dc29782b1055a0a8c1a28311045e07c419b81e70442077419481d30426072433e829905da0bc40e281b3039e06a40ec819f03c606540f6818b061a06040ff8679098212e414885d905a201e416c80bb0526028c052844f0bf2136c2fd4679800e004c002801107b60d3c262844d002e006c012825704b6099c330814708a61a040b782a706420c7c100831704220c3c19381ef043e0cbc0f2833503b608b419e81d106860abc0e382390a120bbc12781b1034e06740c9818902fe05dc16b866705a20a4c05180d701ca0a4421480bb01be04442568085012a030406780f701f604042fd8617099e) (q (ReplayFast.packedGroup 1 0x132433482990522080c168867b02ee06740bf81930311197e00480150006003c003801300220f6c1af84a90a5a14ac294844d002e003401f825704aa) (ReplayFast.packedGroup 0 0x1c00983db094e1a0432f82a90996))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_21 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_21).2 = 0x4000000000000002000080021004140881000090000020040000010102041268 := by rfl
theorem last_21 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002000080021004140881000090000020040000010102041268 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_21 ok_21
set_option maxRecDepth 65536 in
private def pr_22 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83d90015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_22 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_22).2 = 0x80020 := by rfl
theorem last_22 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_22 ok_22
set_option maxRecDepth 65536 in
private def pr_23 : ReplayFast.Prog := (q (ReplayFast.packedGroup 4 0x71c0e881db03ca07bc18782010cc6051c22982a70642084c33282a906560ca410a82210646089c101831103e2079c0ee81d303920bdc178829b03660b940ce8193031205fc16b82930852113c333854d0ace182c15880c3068a037c19e80d7055e144c2fc46678002002c0038013002212a426283f908b6113400b803f04ae095411b82ad0c7e0cdc049833f01760abc05185130bf11996000800b00120054001800f000e004c00883db06be12a4296852b0a520fe422d84350916113400b8291052e0a64151803f04ae095433082cf02ea05f40c3819103360b8c0d882ef0cc6051c2298665043e150c2b284f70a820ac41568345066a08bc19e8337055e0884284821b042a0c8c101831103e2079c0ee81d303920bdc178829b03660b940ce8193031205fc16b82930852144c2fc85fb01ae037c06046658002002c00480150006003c003801307b6129c295852907f2116c21a848b05220a5c14c82a30cc20b3c0ba817d030e06440cd82e303620bbc0e381d103b607940f7830f040208241088219064e084c1548321099a0a9a331c14302811986000800b0006003c1eb83dd07de0a14143814d056a054c0aa815902be059c16382c1051e0f7c146465f801200540038013095214b401f8255046e08c41148339045e0ab41a285670561) (q (ReplayFast.packedGroup 3 0x79c0ee81d303920bdc178829b03660b940ce8193031205fc16b8293089e131c2fc80a301ae02ec06f80990186195c2ad860a8ccb002c00480150006003c008834f0a5a0fac21283ef089a005c00d8025007e095c12d826704aa08dc331814708a6197c25c822f067e0d1415782b10a12147c2c785570c16030c07380df0222034c06a80d901fa043430b85fb0cb2111c222813f04de05242a884930bc217c232fc0010016002400a8003001e001c009801107b60d7c253852d0a5614a41fc845b07d6109421a848b089a005c148829705320a8c01f825704aa197c1118661059e05d40be81870322066c17181b105de) (ReplayFast.packedGroup 2 0x40058009002a000c0078007002600441ed835f094e12a4295852907f2116c1f58425086a122c226801705220a5c14c82a304ae1984167817502fa061c0c8819b05c606c41778663028e114c32f84cd09ea12e415482ad0cca0cdc11083290426082c101831103e2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_23 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_23).2 = 0x4000000000000002000080021008140081000090000020040000010102000260 := by rfl
theorem last_23 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002000080021008140081000090000020040000010102000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_23 ok_23
set_option maxRecDepth 65536 in
private def pr_24 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83d90015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_24 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_24).2 = 0x80020 := by rfl
theorem last_24 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_24 ok_24
set_option maxRecDepth 65536 in
private def pr_25 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x696)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_25 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_25).2 = 0x2220 := by rfl
theorem last_25 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_25 ok_25
set_option maxRecDepth 65536 in
private def pr_26 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x2c0048015000e004c00283d707b60d341a784a7095214b4295828705160a5c0a7866d028a19bc15485650a7e13dc26584c905620a8c15682990ce60a4419b8221043608541918203062207c40f381dd03a6072417881b305ca06740c9818902fe05dc16881690cce0ad40a682850cea112c24b8289056e0af40ad865f0586080418c828d06420a941ad837d0426168c10c823d043e08e419a8343045919be000800b001200540038013000a00441eb83db06be12a42968421080e005c00d8287052e00fc12b825b04aa1994111866d028e0cac10a8323040619bc25984b509e6116422e82ad050a19a4148814d036a0ad41738667033e0b440ca8177031605fc0c0818902f20b640c982d3052606740b5844f05ca06cc0de81c703a2076c0f281ef03ee07fc18f8211064e087c19a86770cf2158c1588345045e0cf419b82af04420ca41098321040207e40f881e703ba074c17b829b0a2617e40728133022204f407d812f0c3e1884237850f0be119e60048015001e0014008835f0a5610842038017007e095c12a8237054617b4188830f00fe07c410080bb03ce0c8405181dd042617e40e9832905ee088414d83370a260cfc15746778002002400a8003001e00141a6834f0a560a2c33681450896125c246828905460ae418782bf04020c640ae8321054a0b14109828d06520d6c1be82210b460cdc11e822f047208d2337c0010016002400a8007002600141eb83db069a0d3c254852d0a560a1c1458297029e19b40a282990cde0ab42b3854909e20ac41518291062207c40f381dd03a6072417881b305ca06740c9818902fe05dc16881690cce0ad40a682850cea112c24b8289056e0af40ad82c30cbe0a34100831906b60c84152821306fa0ca42d18221047a089c11c8343045919d6007800500221084203801704ae19b40a386710bda0b3c03f82d701760a4c051844f083217d2337c0010016002400a800f000e004c002801107ae0f6c1a784c50842101c00b828705160a5c0a782570cda051c33782910ce60cdc110832904260c8410081f903e2079c0ee81d303920bc40d982e5033a064c0c4817f02ee0b440b486670cbe0ad40ad814d057a0a1415b8289089619c416782d70526113c20c85f5014602ec03f80930bda152429f863e8ce7002400a800f000e004c0028011098a14b42108439004a00fc1338255046e19b40a3822f067e0d1415782b10a12159c2b285630b1e18fc04980eb0176044405480f90c2e11542f646718002002c001800f07ae0a1c145814f02a20aec0ac815f02ce0b1c160828f07be0a3232fc009002a000c007852b052e0584161816705920a3416783df02ea0a3c0be848d030e0a8c0c8830f033607bc17181e50362076c17781d1038d199e1458153057a056c33381608cdf00040058009002a000c0078013000a00441eb835d069e0d7c2968421080e005c0138031001a0a1c1458297007e095c12a866d028e12b41fb8285029a0ad40a982bd02b60584333816f02ea05f40c3819103360b8c0d882ef038e07440ed81e503de07dc33581ff0ac6123418f82b104220d14193822f043e0cdc19a8221045a0cf41948343055e084c11c8509064208f4125825304020c5c0fc81f1060e079c18181dd03a6072417b82f1053606cc172819d032606240bf817705ae05c4149816b0a2617d406b81170266037c092813d018a048c097866f051a0b1432f815d051e0afc15c828908ca11bc24a8149054a09bc1df813f076e0f1433882770a1a142c1508619079a0d8c30f82690b7919c6000835d06be005c01d803d001a095c33681470c46186428e864f0ca20a0414185d68cdf0004002834d0cda05140a3835b0b460df41b782a5053e161c287851d0ca119b60a181408cd7002400a800f000a00441af852b081610842038017001a0a5c01f825704aa08dc1518311061e07c410081e70642077410981d30652072417b822105e20a6c19b81b3067e0b94157819d032606240bf82d70526144c2fb80a301ae02ec06f807f010a02f42f6843d08960fcc2ee85fd04da052c13046678006003c1a7828b02d20b240b182c302ba0a3415f83df05720a3c22582888cd3001c00984a70cca088c0df81c903a607740f381f103f2080433482990cce0bcc26084c903960a9c15481d50656077c10a81e9064607cc10181fa8cd3002400a80070026129c254852d0a5600fc12a86650446130c26584f3054e0aa415683210656084c10a8329064608841018337062208bc15183450ac60ac2333c00b001200540038013094e12a4296852b001a00fc12a866504460a642ec82f3024e072c09e81d5026e077c0f481f303f6080c10582130cce0ab433484cd05520ca41958221042a0cdc106822f040a0d1418982b10ac60a8a334c009002a001c00984c50a5a00fc12a82a70c7e0c8c2b282150562086c1a28221045e0cda333c0070026129c332822309ea13dc15382a906460cac10a4665801200540038013095214b401f8255046e08c41148339045e0ab41a285670561198e1af801704ae143423f86248cc30d7c00b803104ae09dc1bd862508fe0a8232fc0010016001c00983d7050e0a2c14b84c108ba0fdc1538299050a0c840a68201056a07e40a981f1057a079c0ad81dd0586074c16581c902e20bc40bb81b302fe0b940c4819d0325) (ReplayFast.packedGroup 6 0xb640bf82d1031205a40c982c3033a0a3417281b305e207240e981dd03ce07c418882030636082c15282130cf60ca411e822104720cdc11a822e8ce300040058009002a003c0038013000a00441ed835f094e12a4296852b080e10e42688033001a0a5c01f8255046e1994111866d028e19bc15384cd09ea130c26082a9055a0a64148832b042a08341028671059e05d40be81870322066c17181b105de071c0e881db03ca07bc0fb81ff040e083c192821d0666197c15185ed0ce60c4c03f80f90256080c0f980bb022204f410581e9013602b405880b701c204ec10981df0bb2195c19481d50cea156c110817f066e062419f8193055e06742c782e50cb206cc13c849105e2177417c8495053618cc28b84bd0c81197e000800b0012005400780070026001400883d707b6129c254852d0842101c00b800d050e0a5c01f825704aa19b40a3866f054e133427a84c309820aa41568299052214ec2b1853505620d14117833704420ca4109820b040607ec0f981e903be07540e582f3036a0b9c0cf81950316060432f8201063208241088327043e0cd4116833d06860abc11c85090a3e08ec11e823f0486091c124824b0cee0a142ec814d00f20ad405d866701460b4416c82930a2a17e233bc0010016001c009801107ae0f6c1af801f050e0a2c14b814f02a20aec0ac866d028a19bc15384c309820a64148867703a6077417f81e7060a0c2433e817f0312064c0ce82df05ca06cc17882f90536145c3358465092a19a40a482a504be1064216826f0cf60a4c14a813f051a0b641e5835907760b0416885ad05920d54147466b8002002c0038013000a00441eb83db069e108420384d1002e0034143828b029e095c33782a709820a4414482b7057a056c0b0866b05a20b6414985f901ae037c05e80cd0bba119c320466b8006003c0b482c905860a3c1ef828c8cd3000400580070026001400883d707b610842038017050e0a2c0a781510576056412b866d0cde0a9c260829108ca11bc24a83f102920a94137867b027e0a341e282c10cd217d414982d905a20b2414783bf076e19ac14e867906c201ec2d280bb06c602ac33182a08cd700041a6835d06be005c00c801b04ae096c3368145028e19ac236808d020602ec08880ab01c6198431285db0a16096414f859f06fe109c2dd46698146035c07280bb01be04440428087011a025405f80c3019a0404334467d8002002c0038013000a00441eb83db0842101c2688017004e00ac00682870516053c0a882bb02b2095c336866f054e1304148817705ae0b4414985150bf2106405180d70176037c03d808d017a0334320846702921774137846f092a0fc409f82a5078a19ec14682c105920a3c1df867904e218a4134848105420dec1e683630b7919e614e83770cf119ee0008005069a19b40a2835b06fa168a33cc0170032009c12b83b706c216942db825904d2176a334c66b0cd119de0038013000a00441af8421080e134400b800d052e095c336866f054e130c14c81c905ee0bc414d81b30a2e0b940ce8193031205fc16b82930bf2106405180d701ca02ec06f8111010a021c0468095017a02fc06180cd0202190425d81490bba09bc23783f1027e19ac1e286688cbf000400580070026001400883d707b60d3c1af84a70952108420384d1002e00f4143828b052e053c12b866d028e19bc15384cd09ea130c26082a9055a0a6414881f903e20c1c0f381dd05fa074c0e482f705e20a6c0d982e5033a064c0c4817f02ee0b5c168829302d2199c32f844f098e17e415a815b0146035c0728133029a0af405d80df022204f414282b7010a021c0468095017e030c0668101021604bc20c828908ca11bc24a83f1029209bc09f83c50cd60a7433482af06760cf41a183350472087c196824d064e08441048317054a19841bb83c10b860a0c1e8864b055519a6000800700260014008834d098a102c21084070872134400d8025001a096c133866d028a051c33782a7099a13d4260851f0c8212f42f3860b0856182422b86170c0e1624323466b805609c423686288cdf00040058009002a001c009800500220f5c1ed834f06be129c254852d0842101c2688017007a0a1c1458297029e00fc12b82550cca088c33681470cde133427a84c309820aa4156829905220cac10a8323040619ac33882cf02ea05f40c3819103360b8c0d882ef038e07440ed81e503de07dc0ff831f04220c9c10f8335045a19cc2b182b1068a0d0c117833d04720cdc157824d04420cbc284851f0652084c1908201062e07e40f8830703ce0c0c0ee81d303920bdc178829b0366145c172819d032606240bf817705ae0b4414981690cce197c2fc82b502b6035c0728133029a0af406f8111027a0a1415b80cd021604bc144864108de125425e8663054a0a7c150866106fe0f0c2e3828307a2192c15546738016002400a800f0a56003414b82a30bda0c4407c81f10222079c07081dd0bb2074c33a81c902fe0bc40c481b303260b940ce466b8002002c00480150006003c1eb834f0a560a1c1458297029e112c246828905460adc18882bd03e2056c0f3816103ba059c0e982cf039205d4178817d0366061c1728191033a066c0c982e3031206c40bf82ef02ee0b5c0e382d10526074433381db056a07940a681ef050a1064335466f8002)) (q (ReplayFast.packedGroup 3 0x8341028671091a0a8c18981f303d2077c0ea867b0526113c32f8419050a17640a68079056a02ec33380a305a217e40bb84c702fe0a6c0c482f903260bc40ce81b305c9197e00780050022102c2108407002e003412b866d028e19c421e844b07e619ec149844f0bea028c06b80bb01be021405e85fd0bba09840a5826c8cf700040058009002a000c007800700260f5c1ed834f094e12a4295828705160a5c0a78665044619bc15384cd09ea130c26082a9055a0a64148832b042a083410286710896125c246828905460adc18982bd03e6056c0f4816103be059c0ea82cf03960bcc0da82e7033e06540c5818105ae) (q (ReplayFast.packedGroup 1 0xc00780070026001400883d707b60d7c253852b0842101c00b800d050e0a5c12b8665044619b40a3866f054e133426184c105520a64148832b042a) (ReplayFast.packedGroup 0 0x40058009002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_26 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_26).2 = 0x4000000000000002040080021004240081000090000020040400010102041260 := by rfl
theorem last_26 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002040080021004240081000090000020040400010102041260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_26 ok_26
set_option maxRecDepth 65536 in
private def pr_27 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83d90015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_27 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_27).2 = 0x80020 := by rfl
theorem last_27 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_27 ok_27
set_option maxRecDepth 65536 in
private def pr_28 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xbbc0e381d103b607940f7830f040213d427b82a705520c84191821304060ca4188822103e2089c32f81e7055e077428981d305ee0a6a334c0010016002400a8003001e001c00983d707b60d3c253852d0a560f741fc845b07de122c142828705220a5c14c82a3029a0ad433082150cd60b3c0ba817d030e06440cd82e303620bbc0e381d103b607940f7830f0402198c15883df051e0b240b0815b02ae0ae414484950cd213d427b82a705520c84191821306320ca4152822106fa089c333822d047a08e41a146698002002c00480150006003c003801307b612a4296852b07f2116c2458291052e0a641518661042a19ac167817502fa061c0c8819b05c606c417781c703a2076c0f281ef061e080433182b1055a195c26682a706420c8c109831904320a9410f837d066a199c116823d04720d0a331c0010016002400a8003001e001c009800500220f6c25384a90a560fe422d83eb084a122c203843905220a5c14c82a30cca051c33582cf02ea05f40c3819103360b8c0d882ef038e07440ed81e503de0c3c10085670aca198c15682a9066e0884194821304160c8410182a70622156c0f881e703ba074c0e482f103660b940ce8193031205fc16b8293089e19a430580d701be030a335c0010016000c00783d707ba0fbc1428287029a0ad40a9815502b2057c0b382c705820a3c1ef828c8cd30004005800500220d7c22d8421080e005c14b829904ae05d416b817d0526061c2fc8191098e066c14d82e305ee0bbc0d846638002002c00480150006003c002801107ae0f6c296852b07ba0fe422d83eb084a0fbc2458421080e10e42688017004600940198285050e0a4414b82990546053415a815302aa056401f825704ce095411b8661042a0834102831303e607a40ef81d503960bcc0da82e7033e06540c581810cca05140a3822f067e08d415782390b1e14242ae823d0486198c30584650186039c0a480df022209bc06b80d9021a04fc30b86590882099422b82790bea0a4c16c82d10cce0a34160816705920b3c14782d702fe06240c982df052a0f2c1ac838706aa16b2333c001000a0d34332814506b6168a332c1430281198e0058009002a000c0078005002214b41f5842507de101c21c84d10036003412d855d0a12182c06180e701be044406a80f5021a17c42ee85510cb119860048015000e004c25384a90a5a00fc12a82370462086c1108661055a0cdc19c822f04460d1419582b10aca0aa2330c009002a001c00984a70a5a00fc12a856709ee0ac41548345065608bc11482228cbf002400a8007002612a4296803f04aa08dc19e833f068a0cdc15885670559) (ReplayFast.packedGroup 4 0x54001800f000e004c002801109520fac212848b0842101c21c801704ae19940a281470cc6197c305854d09f20ab433482a7099a140432b85f9013202ec05146698002002c00480150006003c002801107ae0f6c1a6835d069e0d7c296852b07ba0fe422d848b0842101c00b8285050e0a4414b82990546053415a803f04ae095433082150cca051c33582cf02ea05f40c3819103360b8c0d882ef038e07440ed81e503de0c3c100866305620d1419083230426080c18c82190622087c0f8833503ce0c0c116833d03ba0d0c15781d3047214740e482f704920a7c178829b0366144c17285f9033a028c0c980bb031202640bf817705a205a4334828d0586056c0ab82b905121254152837906fe16ea32fc0010016002400a8003001e001c009800500220f6c1af84a90a5a14ac1fc845b09161084203801705220a5c14c82a3007e095c12a8661042a19ac167817502fa061c0c8819b05c606c417781c703a2076c0f281ef061e080433182b1068a029c06180bb01be026406b85f90cbe0ab432b84cd054e0c84191821304060864188821f03e20cd40f3833d03ba0abc0e9851305ee0a6a32fc0010016002400a8003001e001c00983db06be129c29583f908b6122c148829705320a8c33082150cd60b3c0ba817d030e06440cd82e30362)) (q (ReplayFast.packedGroup 2 0x54001800f07b614ac1fc845b09160a4414b8299054619940a3866b059e1984101831103e2079c0ee81d303920bc40d982e5033a064c0c4817f05ae0a4c227865e8cc3002400a80070026129c254852d007e095433082150cc60ac41a2822f04160c8c10982a7099a13d415482ad06520cdc110465f8016) (ReplayFast.packedGroup 0 0x800b0012)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_28 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_28).2 = 0x4000000000000002040080021008240081000090000020040400010102001260 := by rfl
theorem last_28 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002040080021008240081000090000020040400010102001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_28 ok_28
set_option maxRecDepth 65536 in
private def pr_29 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83d90015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_29 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_29).2 = 0x80020 := by rfl
theorem last_29 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_29 ok_29
set_option maxRecDepth 65536 in
private def pr_30 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x485290029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_30 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_30).2 = 0x80000000000000000800000000000000 := by rfl
theorem last_30 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_30 ok_30
set_option maxRecDepth 65536 in
private def pr_31 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x14b42958435091e15842a3853d006e0a1c14582a305520ab4158814f007e09541a2822f066e088419482130416080c18881f103ce07740e9865f09820a4416882cf02d2199c0ba815b02fa0af40c382b703220a240cd846508de12540d28149035e09bc176813f038a0f141db81cf03b2078c0f6830d03fe081c1078325043a0ccc334866304fa19ac15785150a2e0a4c14d82d705ee05fc17781890362064c0d3819c8cd7002400a8003001e001c009800506be129c254852d0a56123c2b085470a7a0a8c15482ad056200fc12a834506760cf41a183350472087c196824f064e08441048201062e0c3c15281ef03ca076c0e882f5053613ac15583d1071e0e442e646698012005429685610562197c0a281470a1210c4228844f055e0a4c19d82d7068605fc11c81890486064c16f829507960e1c1aa85ac8cc7002400a8003001e001c009835f094e12a4296852b091e15842a3853d05460aa415682b1007e09541a2822f066e088419482130416080c18881f103ce07740e9865f028e198c14d82f505ee074417781db036207940d381ef033a0c3c0c982010632062410482a502fe08441df82d7064e0a4c10f8335045a0cf41a182af0472147c12986688cc7000400480150006003c0038013000a00441a6835d06be129c254852d0a56123c21084070ac2151c29e801700620a8c15482ad056200fc12b8255068a197c0a281470cc60abc19d833d06860cd411c821f04920c9c108820904020c5c18782a503de079418081db03a2071c17781b1034e06740c9818902fe0b5c14985f901ae04cc06f813d0cd604bc27c84ff09fa188c14f827706fe16ea331c009002a000c00780070026001400884a7095214b4295848f0842101c21c85330ac2151c29e8017004a00f415182a9055a0ac401f825704ce09541a2822f066e088419482130416197c0a3851f0cd6037c06b80d90bf2185c14982830b120b5c0bf8189032606740d381b105de071c0e881db03ca07bc1878201063208241528211064e087c1978335055608b41c9838f07220d0c2e7824f04711986000800b0006003c1eb83d9086a0a1c145814f02a20aec0ac815f058e198c330466b80020054001800f000a00441a68435080e10e426885310036003412d865f028e02fc06180cd0c16190425e85e68cd3000400a8003001e0014008834d086a1084203843909a214cc29880170036009401d803d001a095c12d82670cbe051c28a85f901ae039408b80df0222049405f80c3019a0404091860b0c82185c2f384870506193c14085d68ccf000c007843702c20b0c164828d07be0a3a332c00100120054001800f000e004c0028011069a0d7c25384a90a5a14ac21a848f0842101c21c84d10a6215842a3853d002e006c00682a305520ab4158803f04ae096c12a8345045e0cdc11083290426082c101831103e2079c0ee81d30cbe051c0bb82d902fe0a4c0c4844f032606740d381b105de071c17b81d10536076c0f281ef061e0804104832104220a9c19384c7043e17e419a80d7067a037c15780bf0186033428f860b0c8212f42f346618002002c00480150006003c0038013000a0f5c1ec83db069a0d3c25384a90a5a14ac21a848f0ac2151c29e828705160a8c15482ad0562197c0a281710cc20b2c146816306b6057415f8665052213041fb82a7050a053415a815305720af4144815b092a058415282c906fa05bc2d18175047a05f411c818706860644116819b066a069410f81af064e0bb410881c5063e073c0ff81d9061a07b40f146658002002c00480150006003c0038013000a00441eb83d9069a0d3c1af84a7095214b42958435091e1084203843909a214c42b085470a7a005c00d800d050e0a2c15182a9055a0ac40a7825704b6197c0a382cf05a205d4164817d02c2061c0ad8191057a066c0a982b7034a0ad414481af029a12541768285054a07141be81cf0b46076411e81e3047207b41a1830d045a07fc19a8207043e083c193832504220874104831f06660804153833b061e0abc0f785090a3e07940ed81d1038e0bd4177829b0362145c0d3819d032606240bf82d7052610642fa80d701be02fc06180cd0c16190425e85e68cc700040058009002a000c00780070026001400883d707b20f6c1a6835f094e12a4262852d0a5610d42478421080e10e426885310ac2151c29e801700360034143828b05460aa415682b1007e095c12d8255068a08bc19b82210652084c105865f028e0c6418781ef03ca076c0e881c705de06c40d3819d032606240bf81770cc60b240b0815b057a054c15a814d050a0fdc22c8291059e05d416b817d0526061c22784190bea064405180d7033602ec06f81a5012602fc06180cd035e18fc17681c505ea073c14d81d9098e078c0f6830d062e08241088327043e0cd419e82af0a3e182c32084bd0bcd198e000800b00120054001800f000e004c1ed84a7095214b4295848f0ac2151c29e82a305520ab4158803f04aa0d14117833704420ca4109816f05a205d4148817d0982061c15381910642066c18b81a5061a06bc0f682ed03c607140ec81ce8cc300040058003001e0f5c1ec8435050e0a2c0a781510576056416082c90002002c001800f07ae0f641ed8435050e0a2c0b882d105960a4416183f702b60a1415e814d02a60ad232fc1430281) (ReplayFast.packedGroup 4 0xc7c1088327043e0cd419e82af0a2619842fc46678002002c001800f07ae0f6421a82870516199414c8459050a053415a8153057a056c0b486668cc3002c00a8003001e004c002801106be10dc21084390a66005c00d802504ae096c1338665053212cc25a80e50266044409e80fb020204bc30b861f0b0211bc2f846658002002c00480150006003c0038013000a00441eb83d906be129c254852d0a5610dc21a848f0842101c21c85330ac2151c29e80170036009401e828705160a8c15482ad0562053c0a882bb02b200fc12b825b04ce09541a2822f066e088419482130416080c18881f103ce07740e981c90cbe051c17881b30352067c0ca818b03021994330828f07be0a3416081670cd20a9c1908201061e07bc0f281db03a2071c17781b1034e06740c9818902fe198c0ba82d702fa0a4c0c3844f0322066c0d281af05da071417a81cf053607640f181ed061a07fc18b831f04220c9c10f832f066a08b419e8343055e08e4289824f0bf2039408880fb0202185c14185810b120a942f882ab08ca0f241c983910292173c137838f027d198e000800b0006003c1eb83d907b610d4143828b02de0b3c0b486670522056c1fb82bd050a054c15a814c8cd300040058009002a000c0078007002600441eb83d907b60d3c1af84a70952)) (q (ReplayFast.packedGroup 2 0x108420385610a8e14f400b82a305520ab4158803f04ae09541a2822f066e088419482130cbe051c33282990986117415382910642080418781ef03ca076c0e881c7037a06cc0d4819f032a062c0c0866705a205dc16c817f052606242278193033a069c0d881bb038a0bd40e7829b03b2078c0f6830d03fe) (ReplayFast.packedGroup 1 0x2002c00480150006003c0038013000a00441ed835f094e12a4296852b091e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_31 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_31).2 = 0x4000000000000002080080021000240081000090000020040000010102001260 := by rfl
theorem last_31 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000002080080021000240081000090000020040000010102001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_31 ok_31
set_option maxRecDepth 65536 in
private def pr_32 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18433001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_32 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_32).2 = 0x80000000000000000000000000000000800000000000000 := by rfl
theorem last_32 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_32 ok_32
set_option maxRecDepth 65536 in
private def pr_33 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x696)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_33 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_33).2 = 0x2220 := by rfl
theorem last_33 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_33 ok_33
set_option maxRecDepth 65536 in
private def pr_34 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1d04b9)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_34 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_34).2 = 0x20000000000000000000000000000000200000000 := by rfl
theorem last_34 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_34 ok_34
set_option maxRecDepth 65536 in
private def pr_35 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x181a33cc0010016002400a800f00220f5c1a7844d0aea15cc00b8287029e095c0a982b7056a0a240a6844b050a0f7420c85ed0bea01fc05d80a28cef00040058009002a000c00780070026001400883d906be129c254844d0afa15e42bb8573002e0aa4156803f04ae09543368145028e114c32f82bd07c60a2c14b83eb084a0b8c0d882ef038e0bdc0e8829b03b607940f7830f04020c641048321054a08441538327098e087c19785f9066a0aac06b833d0726037c11a8345018608e4158860b04a20ec41d584f90ba919d60048015000e004c25384a90afa15e42bb857305520ab401f8255034e0b940d8829705de14940e382b103a20d140ed833d03ca0cd40f7821f061e0c9c1008211041119ce0058009002a003c00380130022131422685790aee005c00682570cda051c22980a901b2040405d80df022201e404980c301ca17e42fa8419095a176431f83eb084a140430546658002002c00480150006003c0038013000a00441eb83db069e0d7c25384a9089a15a42be85790aee15cc00b8025050e0aa4156814f007e095c13382550cc20564336814708a60b6433282d702fe06240c9819d034e0b940d8829705de14941f083e3038e0ac414681d1068a0b040ed822f03ca0cdc0f78221061e0ca4100821304160c8410182a70622130425c81f10522079c33382d103ba0abc32f82c903a61664284851f056e0a3c17b861705120a6c06c8101023e1054225851701be044409280cd01e6045432885e50bbe121426886408ccb000400583d707b20f6c143866102b205bc0b4816302ba199414682c10586059c0ad82cf05220fdc1fc82850516053415e815305691996000800b00120054001800f000e004c002801107ae0f641ed834b069a0d3c1af84a7095211342b4857d0af215dc2b98017004a0a1c15482ad007e095c1338255046e08c419c8223065608543368145028e114c1ef83e106b60a5c332815b02c2059c164816d059e0a3c16a829107de05f426083f70516061c1538285057e0644191814d0336080c15a82e306220ae40d881f105120bbc0f384150896071c0ee81d103a6076c17b81e5053607bc187820106320c84109832904420cdc117833f046a0d1415782390562166411e83ad0c2a168c08f8371024a0a9408a84990bc91996000800b07ae0f641ed82870cca0a441fb83f9050a0a2c0a682bd02a60ad2332c0010016002400a8003001e001c009800500220f5c1ec834f06be129c25484c5089a15a42bc8577002e0094016828705520ab40a7825704ce19840ac815f02ca19b40a38453059a0b3c16a82c702fa0a3c0c383ef03220a2c0cd82bd05c6054c15b81b1056a0a24177814d082a112c0e3828503a20fdc0ed81e503de0c3c100820904220c9c10f83350cca184405480d90202047c05d80df0222049404080850126033407981150c7e17942ef84b904e611cc268866f0ce208bc19e8337055e088428f83290426082c101831103e2079c0ee81d305ee0a6c28b8651090a1902338c00100120054002834b06ba15f401f8255046a0d1411c82b1048a0ecc1d685b48cdf002c00a8011089a15a42ce859b0c0e0ff42f746658002002400a8007002600441a5834d094e12a42be85790aee0aa4156803f04aa08dc336814708a6142433282af0b2a0cfc19e8337046a0d14110823905620ca411e83ad0426168c105837106320a92336c14302811996000800b00120054001800f000e004c002801107ae0f641a5835d069e0d7c25384a9089a15a42bc85770aea15cc00b8025005a0a1c15482ad029e00fc12b826704aa08dc330815902be142422782af05260cfc16a833702fa08840c383290322084c0cd820b040607ec0f981e903be07540e58667052e0b8c0d8866b03660b940ce8193031205fc16b82cf02ce0b1c0b082c102b60a341ef83e50cca0a3c151828b06220af40f88153056e079c15a828903ba053420a844b03a60a1430a8459023e0a6409282ef022a071c17b85e50bbe074414d827308e6126427081db03ca07bc187820106320824152821106fa0c9c10f832f066a0aac19e8393046a16d412282388cd7002400a80070026129c254857d0af215dc2ba82a9055a00fc12a81bd038e07440ed81e503de07dc0ff86690546149c1588345067a0cd410f83270422082418f8201054e07e426181f10532079c17881dd03a60722334c00700260c4418781f10402079c19081dd054e074c26181c905e20a62333c009002a000c00780070026129c254857d0af215dc2ba82a9055a00fc12a866102b20fa429283e105460ac4146834505820cf40b38335059e087c16b832702fe08440c48209032608040ce830f034e07bc0d881e50376076c0e281d1039e071c0ec82ef03c60a640f684c3061a0a9c18f81fe8ccb00040058009002a000c00783d70aea15cc143866102b2057c1f7845b07ba0a3c14c8285058e0bcc0a682cf036a0ad416b815302fe06240c9819d0cc60a34160865f05a20b640c0818b032a067c0d482e703660a5c17883e903920a8c0e9831103ba07c40f3466380120054001800f0aea15cc1f083e5052e0a8c1728311036607c417881e7039207740e946618002002c1eb83d9050e053c0a881550576054c14582b507ba0534142465f8002002c001800f07b205a416482c3051e056c1f782bd0515) (ReplayFast.packedGroup 6 0xcfc11a8345055e08e41588599047a149c29283ab0c2e0a8c14b80a9026a19d418882e5017604f40df81f1036601fc09881b503ce06f42f682e703ba0fb40cf81d3032a0bdc0c5829b03020b6416881690cbe058c146815d0cfe0afc12e837105720a94144856b0932143c31b466b8002002c00480150006003c1eb83d907b615d42b982870cc20a6422c845b08ba0a141458291029a0ad40a982bd02b605840fc81f103ce07740e981c9037e06d4335829707d20f841f182a3051a0c3c32f81ef05a2079416c81db030207440c581c7032a06f40cf81b3035119ae000800b00120054001800f07ae0f641ed8575050e198414c845908b61174142828b0522053415a8153057a056c17282e70366067c0de8195038e062c0e8818103b60b640f282d103de05a418782c305460f9414646678002002c0048015000e004c1eb83d907b6129c25485790aee15cc14382a9055a00fc12a823704620ce4111832b042a19b40a386610532130c22c845b08ba0a9c142828b05220c8c0a68203056a054c15e815b02c2059c1678509089e0abc149833f0cce0b5c19b829702fe08840c483290326084c0ce866b03660b92330c0010016002400a8003001e001c00983d707b6129c254857d0af215dc2ba8573050e0aa4156803f04aa19840ac866d028e1994151852707ca0f9c1f482b1051a0a5c1a282c1045e059c19b82210652084c105820303f607cc0f481df03aa072c17981b505ce067c0ca818b030219dc284844f055e0a4c33581b305ca06740c9818902fe0b5c0b782cf0cbe0a440a983f7056a053414246778002002c00883d707b611342b48025050e099c336814708a619dc33782930cf60a4433e81b305ca06740c9818902fe05dc168865f02a619e415a8611029a19cc22c82848cfb00441af844d0ad2005c012825704ce19b40a3845305e219ac17c82af0536166428986170bf2040408880e48cf700040058015002600442268569004a099c336814708a612b422e83f90ce6185c308859d0cf519be000800b000e004c1eb83db050e0b64337829109820fdc15382850642053410082b503f2054c0f8865f03ce05bc0ee82d703a605fc0e4818905e2064c0d982e5033919be000800b001200540038013000a00441eb834f06be131422685690af215dc00b8025050e053c12b82670cda051c22982cf05a20b5c164865f02fe0a3c0a982b703120ad41448193029a112c20a819d050a184417283f708b202a406c8101023e06cc05d80df02220494178866b0102021404980cd01e6045417c82af0cde18fc2ef85e50536147c28b84d10ca2121432046778002002c009800500220f5c1ed834f089a15a400b8025050e053c12b82670cda051c22984290956101c149829105b20b44164865f051e0adc144844b082a18442ef811f024a0452332c0010016002400a8007002600441eb83d907b6129c25485790aee0a1c15482ad007e095411b82310672088c1958215041a08143368147062607cc0f481df03aa19d417881b3035219940cf84c308b2116c22e8195054e0a14145829103160c8c0a6818104060ad4188815303e20af40f3815b03ba05840e98167059e05d40be81870322066c0d281af05da07140e781d903c607b418681ff063e0844193821f066a19dc15785090cfa10a414982d705b205fc168818902d2064c161819d0cc60a3233bc009002a001c00984a7095215f42bc85770ae60aa4156803f04aa08dc19f833d066e0d1411082b106521494109829706420b8c10081b1061e0bbc0f781c703ca076c0e8467d80120054001800f00220d7c22685690aea15cc00b802504ae099c336814708a6166430b80a9020202ec088807f01ca17b41f6867d052e0f84146865f05a205dc16c817f052606242fc81930a26067414d81a705ee0bbc0d8467d80220d7c226801704ae0b94171819d0362064c177818905ee05fc14d82d70526144c2fc46758002002400a8007002600441a6835d06be129c254844d0ad215f42bc8577004a00c415482ad007e099c12a823704620ce4111832b042a08343368145028e114c0e482f903a60a6c0ee81e7060a07c418882030636082c1918213054e0ca41108337045e0cfc11a8345055e08e415885990a12147c28b82490c2e040408880f30ca2143c13b850b054a0a7c1d883b50b751996000800b00120054001800f000e004c002801107b60d2c1a684a7095211342b485790aee15cc00e8025007a0aa4156803f04ce095411b866102b2057c3368145028e114c0d4819f032a062c0c08665052610a422786730c2e184414185990b2e16542ce825d055e0cfc19b82210652084c1058203062207c40f381dd03a619d40ce8193031205fc0bb86790cfa0fbc1fc829105a205a433b828d07be0f841ad828f052e0b1c167817502fa061c0c8819b05c606c417781c703a2076c0f281ef061e080418c8209054a08441be83270b46087c11e8335047208d419e46778cc2056416082c302ce056c167867702ea066c0be8191030d19fe000834b069a0eb42d1467d8002002c0048015001e004c1eb83d907b60d3c2ba8573001a0a1c145867b083212b414285d90522053407082d1056a04440b480f902c617b40ae844b057e0ae4144467b801200540078011089a15a42ba8573002e095c2fa80a3017601fc04285ed07e6)) (q (ReplayFast.packedGroup 5 0x66c336819d032606240bf817705a205a433882c303da0a340f183e103b20a5c0e782e3038a06ec0d8466d8002002c00480150006003c003801300220f5c1ec83db069e0d7c25384a9089a15a42be85790aee15d42b98017004a0a1c15482ad007e095c13382550cda051c22986610532130c22c845b08ba0a9c142828b0522053415a8153057a056c333866b052610a433481b30352067c0ca818b030205e4169816b0cbe0a8c0d382e503620a5c0dd852507c20f8c0e282b1051a073c1a282c3058a076411782cb02ba078c19b828f057e07b411082b9061a0ca414481ff0426112c18f83210c2208441008101064e0c3c088821f03de039419a81e50bf20cf40ed82af03a2144c17a829a8cbf00040058009002a000c00783d707b20f6c2b982870cc20a6422c845b08ba0a141458291029a0ad40a982bd02b6058433481b307ca0f9c1f4828d052e197c17282d1033a05dc0c9818902fd19a60048015000e004c008835f094e12a422685690afa15e42bb8575002e009415482ad007e095c13382550cda051c22986610532130c15386670cd60a4c21481bd038e07440ed81e503de07dc0ff831f04220c9c10f83350cd20a8c29382b1068a08bc19e8337055e08842cc83290c2e084c08083210222080407281f90bf207c428981e7053607740e982f68cd3002400a8007002600441af84a7095211342b485790aee005c01282a9055a00fc12b826704aa08dc118833904460cac10a866d028e114c330829909860a9c19182030cce19ac1498429062219a40f8821303ce0ca40ee822103a60cdc17b833f05360abc2cc85130c2e17e4080811101c919c6000800b00120054001800f000e004c002801107ae0f641a5834f094e12a422685690af215dc2ba8017004a00b401b828705520ab412b82670cda05140a3835308a6198414c84c308b2116c15382850516053415a8153057a056c0b086670cd60a4c21481690592058c161815d051a0afc1ef83e506b60ae414782a305120c34225841503fe184418f8101023e08440888125064e039408a821f0bf2177c2f2833504fa119413981490ce209bc117833d027e0cdc157832f0a320aac1c9838f072a16a42e4805900ce018a335c0010016002400a8003001e001c009800500220f5c1ec83db069e0d7c25384a9089a15a42be85790aee15d42b9801d004a0a1c15482ad007e099c12a823704620ce4111832b042a19b40a2814708a6198414c84c308b2116c22e82a7050a0a2c1488323029a080c15a81fb02a607cc15e81e902b6077c0b081d502ce0b3c33382d702fe06240c9819d0cd6080418c832104260ca41108337045e) (ReplayFast.packedGroup 1 0x800b00120054001800f07ae0f641ed8573050e198414c845908b61174142828b0522053415a8153057a056c0b08167059e05d40be81870322)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_35 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_35).2 = 0x8000000000000002000084001000040001000090000020040000050002000260 := by rfl
theorem last_35 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000002000084001000040001000090000020040000050002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_35 ok_35
set_option maxRecDepth 65536 in
private def pr_36 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x165c2ca859d055e19c40be81870322066c17181b105de071c0e881db03ca07bc0fb830f03fe0a8c10383a70a4e0e8c10782b1064a0d1410e833d06660cd419d821f065a0d0c19382ab0472084412282090b5e0c5c1c882a48ce300040058003001e00441eb83d907b60d3c2268569004a0a1c0a782670cca05640af81650cde051c229866907de0a2c3308291059a05d416a82cf0526059c0b0815b057a054c15b82b50512053420a844b050a184420c80a90c0e02ec04246618002002c00480150006003c003801300220f5c1ec839d094e12a422685690af215dc2b98017004a0a1c14b82a9055a00fc12b826704aa08dc118833904460cac10a866f028e114c33483ef051612ac25684c108ba0fdc1538299050a0c8c0a68203056a054c15e815b02c2059c0b6866103f207c40f381dd03a6072417881b305ca06740c9818902fe199c149844f0bea028c07280bb0222021408086170c2216741f986068ccf002400a8003001e0e742ba8573052e0b5416b817d02de061c0b481910586066c14682e307ca06c415182ef061e071c0f781d103ca076a330c0010016002400a8003001e001c009800500220f641a5834d069e0d7c200839d094e12a422685690afa15e42bb85750ae6005c00e8025052e0aa4156803f04ae099c12a82370cde051c229866907de0a2c100866d06320c84109832904420cdc117833f046a0d1415782390562142411e85270c2e0a8c0548101023e0c4405d8111024a07c403f80e5022a079c33581dd0526074c16a81c902fa0bc40c381b303220b940cd819d05c6064c0d8818905de05fc17b82d7053605bc0b4816305860574146865f057e0eb415c85a3051209741b885e509320a92334c0010016002400a8003001e001c009801107ae0f641ed839d094e12a422685690af215dc2ba8573004a0a1c14b82a9055a00fc1338255046e08c419c822306560854337814708a619a40b68661051617b403f80bb014602a43338291095612b4260845d07ee0a9c14c82850646053410182b503f6054c0f982bd03d2056c0ef81d503960bcc0da82e7033e06540c581810cd60a4c16a82d902fa05c40c3867103220a8c0cd82e303620bbc0e381d103b607940f7830f040219b419086170426142419482af04420cfc19b466b8022113400b82570cde051c22785f48ccf00040058009002a000c003801300220f5c1ce84a7095211342b485790aee15d42b98025050e0a5c15482ad007e099c12a823704620ce4111832b042a19bc0a38453059e05d40be81870322066c17181b1037607140e781d903c607b433386170a12113c33582af05260a6419f82d70986116419b817f054e0a14110818906460534194819304060ad4109819d03f6054c19082e503e60af410081b303d2056c0de81df038e07540e881cb03b607040f281b703de0ba418781a10546065c338818d05a6060c16d46678002002c00480150006001c009800500220f5c1ff8405073a129c25485790aee15d42b9803d050e0a5c15482ad007e095411b82830b32165c2ca866d055e07e419f81f1066e079c11081dd0652074c10981c9037e06d4173819f032a062c0c0817905a6199c14c84c308b20a9c1428321029a0ad40a982bd02b619c4151830d03fe0c5c18f82a504220c9c10f832f066a0aac19e8391046a08e412785cb072e173a338c003001e0f941f3828d051e0b2c161466785de199c0e381ef03a207940ed46618002002c004801500060f6c1ce8573052e19bc0a383f908b60a4414c82cf02ea19840be866d030e199c0c881ef0336079417181db036207440e382ee8cdf050c0a04661802211342b4802504ce114c33586610c2d19b60048015000e004c25384a90af215dc01e82a9055a00fc12a8237050616642cb8595055e0cfc19b82210cda0ca4109820a8ccf002400a8003073a15d42b9829703f20c3c0f882a303ce199c0ee82d103a605dc0e4817f05e206240d9819305ca0672336c009002a001c009800500220ffc20284a7095215e42bb82a9055a080418c8209054a0844193821f065e0cd4155833d072208d411c824f0b960e5c2e74661801200540018007002600441ce84a70952131422685790aee15d42b98017052e0aa4156803f04ae095411b80a901b2040405d80df0222024c06180e50c7e198425c851f0a0217e41578293067e0b5c19b817f0442062419481930426067410582e5040606cc0fd82f103e607240f481d303be07740ea81e7039607c41798311036a0a8c1738667033e0b440ca82d903160602335c009002a000c0038013073a129c25485790aee15d42b9829705520ab401f8255046e142422782af05260cfc16b833702fe08840c483290326084c0ce820b05ca080c0d981fb05e207cc0e481e903a6077c0ee81d503ce072c0f882f3062206d415182e70cce067c168819505b2062c0c046698006003c332815902be059c16382c1051e0f7c14646678006003c332815907ca0f9c146828f05920b02332c00100160f5c1ec8287029e05440aa82bb02a60a2c15a83dd029a0a12331c011089a005c12b84290bf1197e000800b07ae0a1c209865f050a0ad40a646618002002c0048015001e001c0098011098a15e42bb83eb084a116c30584b90c7d197e000800b0012005400783d9069e15d42b985ed0516105415f82b90511) (ReplayFast.packedGroup 6 0x95411b866f028e19a41f7828b0cc20a4433a8299098611641538285029a0ad40a982bd02b605840b382cf02ea05f40c3819103360b8c0d881bb0152040408f80bb0222049403f80e5022a198c336830f03de07940ed81d1038e0bd40de829b0366144c17282af033a0cfc19e8193066e08d41a28189044208e4158817f065208f40bb821305a20c840b4831702c619cc0ae828d057e197c1d685a3057209741b88289054a12642f2466d8002002c00480150006003c0038013000a00441eb83d907b60d2c1a6835d069e0d7c2008405073a129c254844d0afa15e42bb8573002e00740168287052e0aa4156803f04ae095411b82310672088c19582150cd20fbc1458661052219d414c84c308b20a9c1428323029a0ad410083190642084c1948221066e08bc19f8235068a0abc11c82b10a2608f4122829b05ee06f40d982e5033a064c0c4817f02ee0b440b481630ce6057414682bf0cbe0eb42d182b904ba0dc414482a50bca126c13985b48ceb00040058009002a000c0078007002600441eb83d907b60d7c1ce84a7095211342b4857d0af215dc2ba8573004a0034143829705520ab401f826704aa08dc118833904460cac10a866f028e114c33483ef051619841488675040219b41048211064e087c19a822d0ce2185c05480d90202047c05d80df0222049403c80850126033407280f3022a199414984290cc619ac20c82850bb2053426182b5054e054c1918321057a080c109815b065205841108167066e0b3c117833f02ea0d14157817d0562144c0c3852705360644151819b06220b8c0f881b103ce0bbc0ee81d305ed1996000800b00120054001800f000e004c00883d907b60d7c1ce84a7095211342b485790aee15d42b9801f0076003414b82a9055a00fc12a823704620ce4111832b042a0834102866502b2057c0b2866f028a051c33483ef0516198414882cd05aa05f40c3819103360b8c0d882ef0cee0af40ad816102ce0b3c16b817f0312064c0ce82e503660bc40e481d303ba079c0f8867905460c4c18881f30612080c0f4820b0646077c10982a703aa0ca426181cb05f208842ec82f305360cdc20981b5045e0cfc1738235055e0b7c11c851f0a2e090c32a857b050215bc2b686070c060a8414a825f081e0d941ac85ac8cf300040058009002a000c007800700260f6c1ce84a7095215f42bc85770ae60a5c15482ad007e095433082910a4e0f94158828d068a0b0c1178169066e0b4411082d906520604109818b04160654101819f03f60b9c0f981b503d20bcc0ef81d5039519de000800b0012005400180070026001400883d707b60d2c1ae834f080a0e74262844d0afa15e42bb8573002e00b41438297029e095c33281590cd219841488153056e0ad4144814d082a112c14285e50bbe1164139840709a2119431f8677051a0b040b382cf05ae05fc0c48193033a0b940d982f10392074c0ee81e703e219e41d385270b6a0ac41228239068519e6000800b00120054001800f000e004c002801107ae0f641a5835d06be10141ce84a7095215e42bb857505520ab401f8255046e08c419c82230656085410682050cd20fb415185a106260c44020806f03e60c6c029807703d2013403981df0b6a174c0ea83b105f20a9424c829a8cef002400a8003001e001c009835f094e12a42bc85770aea0aa4156866f028e0f941518667045e0cf419b82af0442147c19482130416080c18881f103ce07740e982f70536145c32084850ca1199e0008009002a0014008834b06ba10142be803f04aa08d41a28239056209141d685b48ce300040058009002a000c00780070026001400883d707b20f6c1a5834d069e0d7c200839d094e12a422685690afa15e42bb85750ae6005c00e8025050e0a5c15482ad029e00fc12b826704aa08dc332815902be0594337814708a619a41f7828b0cc20a441668509089e0abc149833f067a0b5419b8235068a05f411082390562061c194823d0a4e064410982a30336082c1718203063206c418882ef03e2079c0ee81d303920bdc178829b03660b940ce8193031205fc16b82cf02ce0584160815b051a0af41d682b70b460a2412e8371082a1854152811f0932049408a85e48ceb00040058009002a000c007801107ae0f641ed834f073a11342b48573004a0a1c14b814f04ce19940ac815f02ca19bc0a384530cd20fb41f7828b0cc20a4416681f903e2079c0ee81d303920bc40d982e5033a064c0c4817f02ee0b440b4816302ba19d405180e50176044403f8081010a040432f8671089e0a4c333815b057a054c15b82b50512053422582850c2a16742cd860707fa17ba338c011089a15a401282670cde051c22986710c2d19d6000800b00120054001800f00220f5c1ec83db073a15d42b98287052e19940ac815f02ca19bc0a3866907de0a2c3308291059a19cc14683e505460c3c0f781e503b607440e382ef03620b8c0cd8191030e05f40ba82d5059e0a4c0b3842902c219ac0ad8419057a0a140a982b5029919ce000800b0006003c00883d707b20f6c143866502b219bc0a3866907de0a2c330829105820b0c0b3815b059e0af416b815305260ad4214814d0cd6106414246718002002400a8003000e004c002801106960d74202839d094e12a42be85790aee15d42b9829705520ab401f82550b32)) (q (ReplayFast.packedGroup 4 0xad40a982bd02b605840b382cf02ea05f40c3819103360b8c0d881bb038a073c0ec81e303da0c3418881ff03e20c7c0f3821103ba0c9c0e9821f03920cd40df81b505ce067c0ca818b030205e4169816b0cda142422782af05260cfc16b833702fe08840c483290326084c0ce832105ca08040d9830f037a07bc0e381e503b60742336c0010016002400a8003001e001c009801107ae0f641ed834f06be0e7425384a9089a15e42bb8573002e00b4143829705520ab412b866907de0a2c33082910cea0a642618459054e0a140a682b502a60af40ad816102ce0b3c33980a9023e19b405d8125052601fc08a82d705b205fc168818902d2064c0b182c3033a057414682e5057e197c0d982b9037a0a240e382f7089617940e8829b04e611d40ed866703ca08bc0f78337061e0884100832904260c82339c0010016002400a8003001e001400883d707b20d2c1a6834f080211342b4857d003a0094143803f04ce0954337814708a619a41f7828b0cea0a6422c8285029a0ad430b86110b32097422582af05120cf415c8235068a0afc11c82b102ba08f4162828d075a168a336c0010016002400a8003001e001c009800500220f5c1ec83db06960d341a7835f08020e7425384a9089a15f42bc85770ae6005c00e8287052e0aa4156803f04ae) (q (ReplayFast.packedGroup 3 0x19a41f7828b0cc20a4433a8299098611641538285029a0ad40a982bd02b619b4151852707ca0ac41468345058608bc0b4833705a208840bb832902fe084c0c48321032608040ce81f905ca07c40d981e7037a07740e381d303a2072417b81db037e0a6c0f281b503de0b9c0fb819f03fe065418f818b04220604193817905b2087c1698293066a05ac227833d0ce60abc080851302220394331466d8002002c00480150006003c003801307ae0f641ed839d094e12a42bc85770ae60a1c14b82a9055a00fc12a823704620ce4111832b042a19bc0a3866907de0a2c33082910cea0a642618459054e0a14191814d0406) (ReplayFast.packedGroup 1 0x40058009002a000c007800700260f5c1ec83db06be0e7425384a90afa15e42bb85750ae60a1c14b82a9055a00fc12a866f028e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_36 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_36).2 = 0x8000000000000002000084001000040041000090000020040000090002000260 := by rfl
theorem last_36 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000002000084001000040041000090000020040000090002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_36 ok_36
set_option maxRecDepth 65536 in
private def pr_37 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x54001800f0a5e199c0ac828f0cc60b2414b82c107c20a3232fc0010016002400a8003001e001c009800500220f6c25384a9095e108c21d852f0ad215042be85790aea0074012803d05220aa4156803f04ce095411b866702b2184430b858104ba0a0c2cc8597055e0cfc19b82210652084c10582030ce607c40f381dd03a607240df81b50cbe0a5c1f4852507c20f8c15182b1051a0d14160833d066a087c19382110412080418781ef03ca076c0e881c7037a06cc0d4819f032a062c0c0817905a605ac162815d0cc219bc14782c905a205dc0bf8189032606740d381b105de0a64261845b0ce919be000800b0006003c00983d707b20f6c1a784af050e0a440a783ef08960a2c14482b705720af415a815b029a0b0c142816908b20b4414c817705de05fc0d88189034e06740c9465f8002002c00480150006003c003801307ae0f641ed834f095e15d4143829105ce067c0ca818b030205e4169816b0cbe0a64261845908b60a9c142828b0642053410082b502a60af40ad81610cde19d4225828905720afc0ae8163058a05a414682d107ca05dc151817f061e06240f7819303ca06740ed82e503a206cc0e381bc8ceb00040058009002a003c0038013000a00441ed834f098a12bc211840d081614bc2ba8017003600dc148825704b619c42f6828f00fe0b2405d82d1013a028405180b305b217c414985f50bf2107c20e827d0bc204fc3218475029209ba337c0010016002400a8003001e004c1ed84af0aea0a441f383df05460a3418782c303de05a40f282d103b605dc0e8817f038e06240de819303660b940ce465f8002002c00480150006003c009800500220f6c1af84af084610342978575002e0a4412b866702b20bc40d982e5033a064c0c4817f02ee0b440b4816302ba197c1f383ed07be0a8c14682c102ce0b3c0ba82d702fa0a4c0c3819103360b8c0d882ef038e0bdc0e8829b03b607940f7830f04020c8415384c70bf2028c05d807f0bda0fac212866e8cbf000400583d707b20a1c331828b057e197c1478675059211640b0828502b6053415e81530569197e000800b00120054001800f0026001400883d707b60d2c1a6834f06be12bc211840d0aea005c1438291029e095c338814508960fcc1fa8289056e0ae415e82b502b605340b082c3050a059c14682cf07ca0d6c0ba82d7054605f41498187083206442fa819b01460b8c05d81b100f60bbc2ed81c705ee074414d81db05fa11b423f81e5053a07bc183830f05420c64152837d06ee0e142d1865f00ae019c03046758002002c0048015001e004c002801107b612bc211840d0a5e15d400b800d0522095c333815902be0a3c2f682c700fe03e416780bb02220b5c05180e1052617d420c85d88cc700040058003001e0f5c14383eb084a0fbc22d83dd0cc60a1415a814c8ce7002400a80070026129c25485410afa15e42ba82a9055a00fc12a81f90622080415182090a4e08441588327068a087c19e83348cdf00040058009002a000c00780070026001400883db06be129c25484af0846103421d85410afa15e42ba801705220aa4156803f04ae095433381590ce205140a383e707be0a8c1468311058207c40b381e7059e07740ba81d302fa061c0c8819b05c606c417781c705ee074414d81db03ca07bc18782010632082419082a504220a9c19384c7043e0cbc2fc83350556035c19e839301be08d41a280c304720ac4305825107620eac27c85d48cc700040058009002a000c007800700260f6c1a784a7095212bc2a085790aea0a4415482ad0cce05640af8671028e0a3c33182c705920a34167816107ca05d40ad82a302fa055c0c382b903220a240cd82e303620bbc0e381d103b607940f7830f040208241088327043e19bc19a467182860502337c001001200540038013000a00441a5834d06be12a4211843b0ad215f42bc801d004a00f4156803f04ce095411b86690cd6080c18c831103e2079c0ee81d303920bdc178829b03660b940ce8193031205fc16b82930cda184430b849504ba0a0c2cc8597054a0abc1be833d067e08d41a2833704720ac4197823d049e0ecc15585a30722100c2e783970b9519b60058009002a001c0098005002213142578423081a15042bc801704ae02a408080bb0222024c072863f098e17e2335c009002a001c00980050022129c2548423081a10ec2b485410af2009415482ad007e099c12a823704620ce4111832b042a082c1918213054e0ca41108337067e0abc2cc851f0c2e182c06c80df018519a60048015000e004c25384a90a8215e415482ad007e095411b8509089e0abc149833f05ae0cdc0bf822103120ca40c98213033a082c172820303660c4417881f10392079c0ee81d28ccf000400583d707b20a1c0a7815102aa0aec0a9828b056a0f740a682848ccb000400580150006003c002801107ae0f641a784230876102c2b48017004a0a1c0a7825704ce0fbc14582bd02a60adc15a8289029a112c20a82850bbe027408a80bb024a0204042811f0c2a16742cd860107fa17ba331c0010016000c007801307ae0f6c257828705220fbc22d83dd051e0a6414282f1029a06cc15a82e502a606740aa819302b20624160817f059205dc16846618002002c001800f07b2055c15f815b05160b0c1f782cb051d197e01a827b0b89) (q (ReplayFast.packedGroup 6 0x141ed834b069a129c25484af0a8215e400d829105520ab401f825b04aa08dc333815902be05941668671028a051c32f8509089e10c41578293067e0b5419b817d0442061c19481910426066c10582030ce60b8c33481b1059e0bbc0b381c70582074414681db06b607940f78307061e0a8418c82a506e20df41bd859f0b46017403380568cdb000400580150006003c00983db095e14bc1488671028e197c227829302c20b0c0b3828d059e0f8416b829702fe0b940c4819d032519860048015000e004c25384a90a8215e415482ad007e095411b8671028e197c28482af067e0cdc11083290426082c101867303e2079c0ee81d3039206f417881c70532074426181db054e079419081ef04020c3a335c0010016002400a8003001e001c00983d707b6129c25484af0a5e15042bc828705220aa4156803f04aa08dc33381590ce2051c32f8509089e0abc149833f066e088419482130416080c33981f103ce07740e981c9037e06d41f283e9051a0a5c16082e702ce067c167819505ae062c0bf818103120b640c982d1033a05a417282c30366056c17882bd0532054c22c82b5029a0a1232fc0010016002400a8003001e001c00983d707b20f6c1a7835f094e12a4257852f0a8215f42bc8575050e0a4415482ad007e095411b82310672088c19582150cbe02a406c8101023e02ec06f8111024a01fc04980c3019a039407981150cd60fb41f7828b0cc6056c0b08167059e198414c84c308b20a9c1428323029a080c15a81fb03e607a40ef81d5039607040db866d052e0ba40d08197031a060c33b817f0312064c0ce82e5036606f40e381d103b607940f781f703fe0c7c1088327043e0cd433c828905720afc0ae86750546149c1f282b1051a0d14162833d02d60abc169817905b60604149818b0cde065414d819f05f20b9c0df81b48ceb0c440f881e703ba074c0e48675037e06040da818b05ce067c0ca4679800a00441a784230816005c12b844b082a177a33bc0010016004c002801107b60d3c2578423081a102c00b829104ae05dc16b82d1052605a42fa8163083e057415f82b90512112c2ef46758002002c0048015000e004c002801107b60d2c1a6834f06be129c25484af0846102c2a0857d0af2005c00e829105520ab401f825704aa08dc3388145038e0bdc0e8829b03b607940f7830f04020c84109832904420cdc117833f046a0d141578239056208f41d5866f05260b64168816902c60b0c0ae828d057e0eb42d182b904ba0a2420a85de8cdf00140088423081a005c12b85130bf119b6000800b00120054001800f000e004c002801107b60d7c25384a9095e108c20685410afa15e42ba801705220aa4156803f04ae09541f4852507c20a8c158828d068a0b0c1178169066e0b441108177065205fc10981890642064c100819d061e069c0f781b103ca06ec0ed81c503a2073c0e382f503b206f414d81e3036607b40d4830d033e07fc0ca831f031608440c0832705b2087c14983350bf2144c19e82ae8cc300040058009002a000c007800700260f6c1af84a7095212bc29785410afa15e42ba829105520ab401f82550cc20a5c1f4852507c20a8c158828d068a0b0c1178169066e0b441108177065205fc10981890416064c101819d0622069c0f881b103ce0bbc0ee81c703a607440e482f703b60bc414d81e5036607bc0d4830f033e08040ca832103160a9c0c084c305b219b414946618002002c00480150006001c009800500220f6c1a6835d06be129c25484af081a134c2a0857d0af215d4018829105520ab401f82550ce2051c330816905a205dc0bf81890326067417281b305e207240e981dd03ce07c40fc820104120844193821f066a08b433782a3074e149c1d282b1068a0d0c117833d04720cdc157824904421664194821304160c8410182a703f6147c0f981e9060a077c0ea82f90536145c3208651097a09dc2dc829e8cdf002400a800700260d7c25384a90a8215e415482ad007e095411b82310672088c1958215041a0814189831103e6080c0f4832303be0a9c0ea84c303960be4179829b036a19b41738293033e0b640ca818b03011986000800b00120054001800f000e004c002801107ae0d3c25384a90846103420585410af215d400b828705520ab401f825704aa08dc118833904460cac10a820d040a19c40a281630586057414682bf07ca0d6c151831303e607a40ef81d50cc20bc40d982e5033a064c0c4817f05ae0a4c2fa8419083e0a140a682b505720a2422585de8cc300040048015000e004c1a5834d06be129c25485410afa15e415482ad007e095411b82310672088c1958215041a19c40a381c905f2074c14d81dd03ce07c418882030636082c1918213054e0ca41108337045e0cfc11a8345055e08e415885990a2e147c328823d075a143c2d183710549198e000800b000a00441eb834f0846102c00b8287029e095c15e8665056e106c144844b0bbd19ae000800b00120054001800f000e004c002801107b613142578423081a10ec29785410af215d400b829104ae199c0ac8671028e17b41f5842508b6182c33582990c7e147c1018501055e17e4339829303e2079c0ee81d303920bc40d981a9033e06540c5818105b20b4433183e307be0a5c14682e5058206740b38193059e06240bf82d68cc7) (ReplayFast.packedGroup 4 0x40058009002a003c003801307b20f6c25384a9095e14bc2a085790aea0a4415482ad007e095411b8671028e197c284844f055e0a4c19f833704420ca4109820b040619cc0f881e703ba074c0e48665052e199c16782d702fe06240c9819d05ca06cc178866105320a8c22d866b0515199e001800f0cce05640af866d02ce0b1c160828f07be0a32332c0010016002400a8003001e004c1ed84af0aea0a4433381590ce2051c32f844f052619b41f483e107c60a8c146828f0cc20b040d982c903520b440cf82d9032a062c0c0466d8002002c00480150006003c0038013000a00441eb83d907b60d2c1a784a7095212bc211843b0a5e15a42a0857d0af215d400c8025050e0a4415482ad029e00fc13382550cce05640af8165059a19c40a2814706a6197c284844f055e0a4c16a817d030e06440cd81a5035e0fb41f7828b0cd60a8c33081b30352067c0ca818b03020b6416881690cda056c15e86650cc6054c15b841b013a045415a8289017604940a6844b0102047c142861508b2165c2ca859b053217bc176847d04b207140e781d903c607b418681ff040e083c192821d06660cec334829707421494158834506860cf411c833504820cb41558393071e16a2334c0010016002400a80070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_37 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_37).2 = 0x8000000000000002000088001000040001000090000020040000050002000260 := by rfl
theorem last_37 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000002000088001000040001000090000020040000050002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_37 ok_37
set_option maxRecDepth 65536 in
private def pr_38 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x284090021)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_38 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_38).2 = 0x8000000000000000000000000000000080000000000 := by rfl
theorem last_38 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_38 ok_38
set_option maxRecDepth 65536 in
private def pr_39 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x485710029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_39 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_39).2 = 0x8000000000000000000000000000000080000000000000000000000000000000 := by rfl
theorem last_39 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_39 ok_39
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit_pin (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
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
      exact peel_all [127,255] _ (Reuse27.last_39 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b63,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_85 : (∃ i,(z i).2.val=20 ∧ (z i).1≠(z 0).1)
      ·
        have b85 : plus l z d 85 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 85 = true ↔ (∃ i,(z i).2.val=20 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 20 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_85)
        by_cases h_21 : (∃ i,(z i).2.val=20 ∧ (z i).1=(z 0).1)
        ·
          have b21 : plus l z d 21 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 21 = true ↔ (∃ i,(z i).2.val=20 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 20 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_21)
          exact peel_all [43,171] _ (Reuse27.last_38 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b21,b85]) rfl
        ·
          have b21 : plus l z d 21 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 21 = true ↔ (∃ i,(z i).2.val=20 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 20 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_21) (eq.mp a))
          exact peel_all [5,6,9,25,40,42,66,77,100,103,120,138,156,171,175,193,255] _ (Reuse27.last_37 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b21,b33,b38,b50,b51,b60,b69,b78,b85,b87,b96,b127]) rfl
      ·
        have b85 : plus l z d 85 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 85 = true ↔ (∃ i,(z i).2.val=20 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 20 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_85) (eq.mp a))
        by_cases h_21 : (∃ i,(z i).2.val=20 ∧ (z i).1=(z 0).1)
        ·
          have b21 : plus l z d 21 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 21 = true ↔ (∃ i,(z i).2.val=20 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 20 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_21)
          exact peel_all [5,6,9,25,40,43,66,77,100,103,120,126,138,156,170,175,193,255] _ (Reuse27.last_36 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b21,b33,b38,b50,b51,b60,b63,b69,b78,b85,b87,b96,b127]) rfl
        ·
          have b21 : plus l z d 21 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 21 = true ↔ (∃ i,(z i).2.val=20 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 20 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_21) (eq.mp a))
          exact peel_all [5,6,9,25,40,42,66,77,100,103,120,138,156,170,175,193,255] _ (Reuse27.last_35 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b21,b33,b38,b50,b51,b60,b69,b78,b85,b87,b96,b127]) rfl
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
          exact peel_all [33,161] _ (Reuse27.last_34 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b16,b80]) rfl
        ·
          have b16 : plus l z d 16 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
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
              exact peel_all [5,9,13] _ (Reuse27.last_33 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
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
                  exact peel_all [59,187] _ (Reuse27.last_32 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b29,b93]) rfl
                ·
                  have b29 : plus l z d 29 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 28 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
                  exact peel_all [5,6,9,12,25,32,40,66,77,100,103,120,127,138,141,156,161,175,187,193,254] _ (Reuse27.last_31 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b16,b20,b33,b38,b50,b51,b60,b63,b69,b70,b78,b80,b87,b93,b96,b127]) rfl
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
                  exact peel_all [59,127] _ (Reuse27.last_30 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b29,b63]) rfl
                ·
                  have b29 : plus l z d 29 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 28 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
                  by_cases h_73 : (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1)
                  ·
                    have b73 : plus l z d 73 = true := by
                      rw [plus,if_pos (by decide)]
                      have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
                        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                        change assign z (slot 8 1) = true ↔ _
                        rw [cell (p:=z) (by decide) (by decide)]
                        simp [Seen,col,layer,pack]
                      exact eq.mpr (h_73)
                    by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
                    ·
                      have b9 : plus l z d 9 = true := by
                        rw [plus,if_pos (by decide)]
                        have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                          change assign z (slot 8 0) = true ↔ _
                          rw [cell (p:=z) (by decide) (by decide)]
                          simp [Seen,col,layer,pack]
                        exact eq.mpr (h_9)
                      exact peel_all [5,19] _ (Reuse27.last_29 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
                    ·
                      have b9 : plus l z d 9 = false := by
                        rw [plus,if_pos (by decide)]
                        have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                          change assign z (slot 8 0) = true ↔ _
                          rw [cell (p:=z) (by decide) (by decide)]
                          simp [Seen,col,layer,pack]
                        exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
                      exact peel_all [5,6,9,12,25,32,40,58,66,77,100,103,120,127,138,141,147,156,161,175,186,193,254] _ (Reuse27.last_28 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b16,b20,b29,b33,b38,b50,b51,b60,b63,b69,b70,b73,b78,b80,b87,b93,b96,b127]) rfl
                  ·
                    have b73 : plus l z d 73 = false := by
                      rw [plus,if_pos (by decide)]
                      have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
                        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                        change assign z (slot 8 1) = true ↔ _
                        rw [cell (p:=z) (by decide) (by decide)]
                        simp [Seen,col,layer,pack]
                      exact Bool.eq_false_iff.mpr (fun a => (h_73) (eq.mp a))
                    by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
                    ·
                      have b9 : plus l z d 9 = true := by
                        rw [plus,if_pos (by decide)]
                        have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                          change assign z (slot 8 0) = true ↔ _
                          rw [cell (p:=z) (by decide) (by decide)]
                          simp [Seen,col,layer,pack]
                        exact eq.mpr (h_9)
                      exact peel_all [5,19] _ (Reuse27.last_27 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
                    ·
                      have b9 : plus l z d 9 = false := by
                        rw [plus,if_pos (by decide)]
                        have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                          change assign z (slot 8 0) = true ↔ _
                          rw [cell (p:=z) (by decide) (by decide)]
                          simp [Seen,col,layer,pack]
                        exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
                      exact peel_all [5,6,9,12,18,25,32,40,58,66,77,100,103,120,127,138,141,146,156,161,175,186,193,254] _ (Reuse27.last_26 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b9,b12,b16,b20,b29,b33,b38,b50,b51,b60,b63,b69,b70,b73,b78,b80,b87,b93,b96,b127]) rfl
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
              exact peel_all [5,9,13] _ (Reuse27.last_25 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              by_cases h_73 : (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1)
              ·
                have b73 : plus l z d 73 = true := by
                  rw [plus,if_pos (by decide)]
                  have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
                    rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                    change assign z (slot 8 1) = true ↔ _
                    rw [cell (p:=z) (by decide) (by decide)]
                    simp [Seen,col,layer,pack]
                  exact eq.mpr (h_73)
                by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
                ·
                  have b9 : plus l z d 9 = true := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 8 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact eq.mpr (h_9)
                  exact peel_all [5,19] _ (Reuse27.last_24 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
                ·
                  have b9 : plus l z d 9 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 8 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
                  exact peel_all [5,6,9,25,32,40,66,77,100,103,120,127,138,140,147,156,161,175,193,254] _ (Reuse27.last_23 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b20,b33,b38,b50,b51,b60,b63,b69,b70,b73,b78,b80,b87,b96,b127]) rfl
              ·
                have b73 : plus l z d 73 = false := by
                  rw [plus,if_pos (by decide)]
                  have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
                    rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                    change assign z (slot 8 1) = true ↔ _
                    rw [cell (p:=z) (by decide) (by decide)]
                    simp [Seen,col,layer,pack]
                  exact Bool.eq_false_iff.mpr (fun a => (h_73) (eq.mp a))
                by_cases h_9 : (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1)
                ·
                  have b9 : plus l z d 9 = true := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 8 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact eq.mpr (h_9)
                  exact peel_all [5,19] _ (Reuse27.last_22 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b9]) rfl
                ·
                  have b9 : plus l z d 9 = false := by
                    rw [plus,if_pos (by decide)]
                    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
                      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                      change assign z (slot 8 0) = true ↔ _
                      rw [cell (p:=z) (by decide) (by decide)]
                      simp [Seen,col,layer,pack]
                    exact Bool.eq_false_iff.mpr (fun a => (h_9) (eq.mp a))
                  by_cases h_65 : (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1)
                  ·
                    have b65 : plus l z d 65 = true := by
                      rw [plus,if_pos (by decide)]
                      have eq : total l z d 65 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) := by
                        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                        change assign z (slot 0 1) = true ↔ _
                        rw [cell (p:=z) (by decide) (by decide)]
                        simp [Seen,col,layer,pack]
                      exact eq.mpr (h_65)
                    by_cases h_1 : (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1)
                    ·
                      have b1 : plus l z d 1 = true := by
                        rw [plus,if_pos (by decide)]
                        have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                          change assign z (slot 0 0) = true ↔ _
                          rw [cell (p:=z) (by decide) (by decide)]
                          simp [Seen,col,layer,pack]
                        exact eq.mpr (h_1)
                      exact peel_all [3,5,6,9,12,18,25,32,40,66,77,100,103,120,127,131,138,140,146,156,161,175,193,254] _ (Reuse27.last_21 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b6,b9,b12,b16,b20,b33,b38,b50,b51,b60,b63,b65,b69,b70,b73,b78,b80,b87,b96,b127]) rfl
                    ·
                      have b1 : plus l z d 1 = false := by
                        rw [plus,if_pos (by decide)]
                        have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                          change assign z (slot 0 0) = true ↔ _
                          rw [cell (p:=z) (by decide) (by decide)]
                          simp [Seen,col,layer,pack]
                        exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
                      exact peel_all [2] _ (Reuse27.last_20 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
                  ·
                    have b65 : plus l z d 65 = false := by
                      rw [plus,if_pos (by decide)]
                      have eq : total l z d 65 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) := by
                        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                        change assign z (slot 0 1) = true ↔ _
                        rw [cell (p:=z) (by decide) (by decide)]
                        simp [Seen,col,layer,pack]
                      exact Bool.eq_false_iff.mpr (fun a => (h_65) (eq.mp a))
                    by_cases h_1 : (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1)
                    ·
                      have b1 : plus l z d 1 = true := by
                        rw [plus,if_pos (by decide)]
                        have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                          change assign z (slot 0 0) = true ↔ _
                          rw [cell (p:=z) (by decide) (by decide)]
                          simp [Seen,col,layer,pack]
                        exact eq.mpr (h_1)
                      exact peel_all [130] _ (Reuse27.last_19 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b65]) rfl
                    ·
                      have b1 : plus l z d 1 = false := by
                        rw [plus,if_pos (by decide)]
                        have eq : total l z d 1 = true ↔ (∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) := by
                          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                          change assign z (slot 0 0) = true ↔ _
                          rw [cell (p:=z) (by decide) (by decide)]
                          simp [Seen,col,layer,pack]
                        exact Bool.eq_false_iff.mpr (fun a => (h_1) (eq.mp a))
                      exact peel_all [2] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl <;> simp [b1]) rfl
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
          by_cases h_112 : (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1)
          ·
            have b112 : plus l z d 112 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 47 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_112)
            by_cases h_48 : (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1)
            ·
              have b48 : plus l z d 48 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 47 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_48)
              exact peel_all [97,225] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b48,b112]) rfl
            ·
              have b48 : plus l z d 48 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 47 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_48) (eq.mp a))
              exact peel_all [5,6,9,25,33,40,66,77,96,100,103,120,127,138,156,160,175,193,225,254] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b20,b33,b38,b48,b50,b51,b60,b63,b69,b78,b80,b87,b96,b112,b127]) rfl
          ·
            have b112 : plus l z d 112 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 47 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_112) (eq.mp a))
            by_cases h_48 : (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1)
            ·
              have b48 : plus l z d 48 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 47 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_48)
              exact peel_all [5,6,9,25,33,40,66,97,100,103,120,127,138,156,160,175,193,254] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b20,b33,b48,b50,b51,b60,b63,b69,b78,b80,b87,b96,b127]) rfl
            ·
              have b48 : plus l z d 48 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 47 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_48) (eq.mp a))
              exact peel_all [5,6,9,25,33,40,66,77,96,100,103,120,127,138,156,160,175,193,224,254] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b20,b33,b38,b48,b50,b51,b60,b63,b69,b78,b80,b87,b96,b112,b127]) rfl
        ·
          have b16 : plus l z d 16 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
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
              exact peel_all [5,6,9,25,30,32,40,66,77,100,103,120,127,138,156,159,160,175,193,254] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b20,b33,b38,b50,b51,b60,b63,b69,b78,b79,b80,b87,b96,b127]) rfl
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
              exact peel_all [5,6,9,25,31,32,40,66,77,100,103,120,127,138,156,158,160,175,193,254] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b20,b33,b38,b50,b51,b60,b63,b69,b78,b79,b80,b87,b96,b127]) rfl
            ·
              have b15 : plus l z d 15 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 14 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
              exact peel_all [5,6,9,25,30,32,40,66,77,100,103,120,127,138,156,158,160,175,193,254] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b16,b20,b33,b38,b50,b51,b60,b63,b69,b78,b79,b80,b87,b96,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_81 : (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1)
      ·
        have b81 : plus l z d 81 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 81 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 16 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_81)
        by_cases h_17 : (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1)
        ·
          have b17 : plus l z d 17 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 16 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_17)
          exact peel_all [5,35] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b17]) rfl
        ·
          have b17 : plus l z d 17 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 16 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_17) (eq.mp a))
          exact peel_all [5,6,9,25,40,66,77,100,103,120,126,138,156,163,175,193,254] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b50,b51,b60,b63,b69,b78,b81,b87,b96,b127]) rfl
      ·
        have b81 : plus l z d 81 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 81 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 16 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_81) (eq.mp a))
        by_cases h_17 : (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1)
        ·
          have b17 : plus l z d 17 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 16 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_17)
          exact peel_all [5,35] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b17]) rfl
        ·
          have b17 : plus l z d 17 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 16 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_17) (eq.mp a))
          by_cases h_109 : (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1)
          ·
            have b109 : plus l z d 109 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 44 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_109)
            by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
            ·
              have b45 : plus l z d 45 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_45)
              exact peel_all [91,219] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b45,b109]) rfl
            ·
              have b45 : plus l z d 45 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
              exact peel_all [5,6,9,25,34,40,66,77,90,100,103,120,126,138,156,162,175,193,219,254] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b33,b38,b45,b50,b51,b60,b63,b69,b78,b81,b87,b96,b109,b127]) rfl
          ·
            have b109 : plus l z d 109 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 44 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_109) (eq.mp a))
            by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
            ·
              have b45 : plus l z d 45 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_45)
              exact peel_all [5,6,9,25,34,40,66,77,91,100,103,120,126,138,156,162,175,193,218,254] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b17,b20,b33,b38,b45,b50,b51,b60,b63,b69,b78,b81,b87,b96,b109,b127]) rfl
            ·
              have b45 : plus l z d 45 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 44 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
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
                  exact peel_all [5,6,9,16,25,34,40,66,77,90,100,103,120,126,138,145,156,162,175,193,218,254] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b17,b20,b33,b38,b45,b50,b51,b60,b63,b69,b72,b78,b81,b87,b96,b109,b127]) rfl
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
                  exact peel_all [5,6,9,16,25,34,40,66,77,90,100,103,120,126,138,144,156,162,175,193,218,254] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b17,b20,b33,b38,b45,b50,b51,b60,b63,b69,b72,b78,b81,b87,b96,b109,b127]) rfl
