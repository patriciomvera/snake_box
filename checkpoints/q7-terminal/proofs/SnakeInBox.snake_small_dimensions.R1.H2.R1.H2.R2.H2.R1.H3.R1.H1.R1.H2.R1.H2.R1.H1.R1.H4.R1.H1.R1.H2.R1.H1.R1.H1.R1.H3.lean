import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 466329117457) (leaf 131404458746023)) (.fork (leaf 66526426882121) (leaf 4407807))) (.fork (.fork (leaf 70926889590849) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 56628540203047)) (.fork (leaf 1030024147065341137164166103072) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 70927023824959) (leaf 62129454243881))) (.fork (.fork (leaf 52615184480) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 53418339))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))) (.fork (.fork (leaf 139104396091565) (leaf 86322065858587)) (.fork (leaf 9328181252) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4456847)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 121510599237829))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 434381398715)))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 141304358904001)) (.fork (leaf 4522455) (leaf 59930162339885))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 689) (leaf 113811198713999))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029))) (.fork (.fork (leaf 96211495673895) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 4407735)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 43219853397)) (.fork (leaf 1183547452574598831010953281630) (leaf 66528440279127))) (.fork (.fork (leaf 138005018599635) (leaf 106113677893777)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4538825))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 106115691389089)))) (.fork (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 4440491) (leaf 139105066770555))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 124807926014083) (leaf 130307766132963))) (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 601) (leaf 911196409186092210184163819568)))) (.fork (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 85218258280467))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 4424189) (leaf 4538837))) (.fork (.fork (leaf 69827243663423) (leaf 455724622579)) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 4227393) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 58384681) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 4489723) (leaf 4374829)) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (.fork (leaf 56630687899719) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42334217805837))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 435992208065) (leaf 114912723574861))) (.fork (.fork (leaf 57285435) (leaf 141304224686273)) (.fork (leaf 62125695672337) (leaf 16079800114231795843)))) (.fork (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (.fork (leaf 476933612333) (leaf 48934106603593)) (.fork (leaf 140204578889951) (leaf 96214717030447))))) :=
  ⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (.fork (leaf 94018647187587) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523)))) (.fork (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 4342099) (leaf 4424185))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086)))) (.fork (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 1163737993836125587323841855574))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 44964896879) (leaf 44535523156041)) (.fork (leaf 4440533) (leaf 69827243728991)))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 31339772813353))) (.fork (.fork (leaf 140202833862871) (leaf 53565813)) (.fork (leaf 4424177) (leaf 57465681))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 7194383321030331514884)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4489697)) (.fork (leaf 732911281978543932467369525284) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 4473237) (leaf 623))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 53330676293661) (leaf 121510062301325))) (.fork (.fork (leaf 141304224751841) (leaf 62125695672361)) (.fork (leaf 123709622509781) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 444985893593) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 135804653068499)) (.fork (leaf 457201197817) (leaf 647))))) :=
  ⟨⟨⟨(monoC true 3 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 69826975162455)) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 4473267) (leaf 575)) (.fork (leaf 1168683104938148213610415063128) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 4522451))) (.fork (.fork (leaf 70926889607261) (leaf 117111747322053)) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)))) (.fork (.fork (.fork (leaf 4972718) (leaf 139103322218653)) (.fork (leaf 53008689) (leaf 53330676293663))) (.fork (.fork (leaf 112713566101581) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 141304358969569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 45636067449) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 443643552467) (leaf 136905775308983)) (.fork (leaf 58022805) (leaf 4489725))) (.fork (.fork (leaf 66527500738601) (leaf 53823291506)) (.fork (leaf 641) (leaf 128106594902153))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890896077) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384693) (leaf 4588027)) (.fork (leaf 70927023825015) (leaf 52212482138))) (.fork (.fork (leaf 631) (leaf 437334549187)) (.fork (leaf 121509793800269) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)) (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361))))) :=
  ⟨⟨⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 140204578824383))) (.fork (.fork (leaf 70927023611969) (leaf 85214097530891)) (.fork (leaf 16079734143533146123) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 655)) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (.fork (leaf 56628540153895) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 1223161534422098876556561989742)) (.fork (leaf 56908557) (leaf 4424129))) (.fork (.fork (leaf 48856629288) (leaf 46734143692805)) (.fork (leaf 55073325) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 138003407855771))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 70926889525345) (leaf 4506055)) (.fork (leaf 16079778123998781467) (leaf 665)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 141302345244833)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 131407143526567) (leaf 455456154355))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 121509793341517) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 80823433846787) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 1104319288879598739917588643902))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 1044890913106887354177939357734)) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 56631493189671)) (.fork (leaf 55401045) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 434515632827) (leaf 35736342732817))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 141304358772929) (leaf 35737416605737))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (.fork (leaf 5014110) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 62129453998121)) (.fork (leaf 54494462076) (leaf 136905372803303))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 29140078370853))) (.fork (.fork (leaf 4506061) (leaf 66528440279095)) (.fork (leaf 138005018599603) (leaf 57645927)))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 106115691323553)) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)))) (.fork (.fork (.fork (leaf 4489643) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 40669405231))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 52822711) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 57088803) (leaf 66526426865737)) (.fork (leaf 123710025179351) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 1208304440598833875861399470184)) (.fork (leaf 56171187) (leaf 45501833335))) (.fork (.fork (leaf 443509318355) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 4555181))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 69827243532351)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (.fork (leaf 439079592649) (leaf 1138976170883411369896697167948)) (.fork (leaf 4530727) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 4588001))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 5 11 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629)))) (.fork (.fork (.fork (leaf 436126442177) (leaf 53330676293649)) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 4456879) (leaf 141304224555201)) (.fork (leaf 123709622509769) (leaf 138004616012003))))) :=
  ⟨⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 58383297) (leaf 140204578889919)) (.fork (leaf 70927023743073) (leaf 85214231765019))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 53332287299617))))) :=
  ⟨⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (.fork (leaf 4456927) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 103915996995637)))) (.fork (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 55056939))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 58384743) (leaf 1054795642494563965795006758954)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4571537) (leaf 599)) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257376845) (.fork (leaf 4456943) (leaf 53332287332425))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 70926889394241)) (.fork (leaf 85218258313243) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 56138415) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 69823350956087))) (.fork (.fork (leaf 54122937) (leaf 53331750412365)) (.fork (leaf 473980461859) (leaf 4440493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 69827243728959)) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 4358451) (leaf 136903762026697))) (.fork (.fork (leaf 89620063739907) (leaf 4227357)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061)))) (.fork (.fork (.fork (leaf 58384669) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 41877512257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 56351433)) (.fork (leaf 5218911) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 476799378221) (leaf 96218744414255))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 15976151900248694787) (leaf 4522391)) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 4489627))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607)))) (.fork (.fork (.fork (leaf 452771472107) (leaf 139103053717709)) (.fork (leaf 121510062301381) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 4456919))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 62128917192783) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 1005262323854377006304043515926))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 66524279119913) (leaf 53746059))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 40133315338245) (leaf 68725987057741))) (.fork (.fork (leaf 99513654485043) (leaf 4440451)) (.fork (leaf 102814740209691) (leaf 56711925)))) (.fork (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 4506023) (leaf 58384695)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023825007) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 53401953)) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 140200551833775) (leaf 124802288148579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133) (leaf 1188499817268455153417690808416)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 140204578693311) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 4440565))))) :=
  ⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759)))) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 70925010083873) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))))) :=
  ⟨⟨⟨(monoC true 28 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 139104127590573))) (.fork (.fork (leaf 734096635537178628) (leaf 792339658304644129070137147424)) (.fork (leaf 4456929) (leaf 4505999)))) (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 95119232573485)) (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4440549) (leaf 4440469)) (.fork (leaf 55417431) (leaf 4555189))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 16512123694669062235) (leaf 4456937)))) (.fork (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 54628696190))))) :=
  ⟨⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 4538829) (leaf 139104933028021)) (.fork (leaf 123708011454621) (leaf 472235418401)))) (.fork (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 1134023806189564056888371396682)) (.fork (leaf 140203907735759) (leaf 4407707))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47782756376) (.fork (leaf 133606166782051) (leaf 54893079))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 4506027) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541))) (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 4972590))))) :=
  ⟨⟨⟨(carry (missingC h 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 432904823479) (.fork (leaf 911196409186092210184164016176) (leaf 112706183602245))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 70926084087873)) (.fork (leaf 85218258280459) (leaf 62129722662957))) (.fork (.fork (leaf 48933703852041) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679))))) :=
  ⟨⟨⟨(incC true 1 2 2 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54155709) (.fork (leaf 62127843434569) (leaf 4571553))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4555249) (leaf 132504104607917)) (.fork (leaf 4407683) (leaf 4342045))))) :=
  ⟨⟨⟨(monoC true 8 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16476112489837125755) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 4456895))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 4456871) (leaf 72019286777859)) (.fork (leaf 1158785629216065251710269030484) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 53385567)) (.fork (leaf 67627683438643) (leaf 141303956250849))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 123709085573325)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (.fork (leaf 16084238292916330507) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 43891023967))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852)) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4473305)) (.fork (leaf 4506059) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 841863304062557166928214507588))))) :=
  ⟨⟨⟨⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 134702859460661) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 66526963769429) (leaf 70926621089889))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 62127843434573))) (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645)))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 66524279136309)) (.fork (leaf 438945358537) (leaf 4489713))))) :=
  ⟨⟨⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 107212249784323))) (.fork (.fork (leaf 4243741) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 4440571)) (.fork (leaf 4358445) (leaf 4555237))) (.fork (.fork (leaf 4538773) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 53221707)) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 16084304263614980227) (leaf 461630923525)) (.fork (leaf 140200686117047) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 445120127705) (leaf 53331750395921)) (.fork (leaf 1242968575382764907675556167798) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 70927023808609) (leaf 15971647750865510403))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 577) (leaf 99509359386645)) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 46734412161093) (leaf 133606435217507))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 4440501)) (.fork (leaf 53025075) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 4473303)) (.fork (leaf 86322064891931) (leaf 106115557138605))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 643)))) (.fork (.fork (.fork (leaf 53762445) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (.fork (leaf 4465183) (leaf 140203907735783)) (.fork (leaf 120406926254107) (leaf 464584073995))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 47380054034) (leaf 125909316690019)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4571559)) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))))) :=
  ⟨⟨⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 70926889590881) (leaf 85218258296859)) (.fork (leaf 136904835899561) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 657) (leaf 33538661785629)) (.fork (leaf 473711993635) (leaf 103916265447477))) (.fork (.fork (leaf 138003542139035) (leaf 112705378295877)) (.fork (leaf 1223157303181730225354450518126) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 55531042086981) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 466329117457) (leaf 131404458746023)) (.fork (leaf 66526426882121) (leaf 4407807))) (.fork (.fork (leaf 70926889590849) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 442166977231) (leaf 56628540203047)) (.fork (leaf 1030024147065341137164166103072) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 70927023824959) (leaf 62129454243881))) (.fork (.fork (leaf 52615184480) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 53418339)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))) (.fork (.fork (leaf 139104396091565) (leaf 86322065858587)) (.fork (leaf 9328181252) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4456847)) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 121510599237829))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 434381398715)))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 141304358904001)) (.fork (leaf 4522455) (leaf 59930162339885))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 689) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029))) (.fork (.fork (leaf 96211495673895) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 4407735)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 43219853397)) (.fork (leaf 1183547452574598831010953281630) (leaf 66528440279127))) (.fork (.fork (leaf 138005018599635) (leaf 106113677893777)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4538825))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 106115691389089)))) (.fork (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 4440491) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 124807926014083) (leaf 130307766132963))) (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 601) (leaf 911196409186092210184163819568)))) (.fork (.fork (.fork (leaf 4506095) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 85218258280467))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 4424189) (leaf 4538837))) (.fork (.fork (leaf 69827243663423) (leaf 455724622579)) (.fork (leaf 1084509830362490931464203583542) (leaf 42817151055)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 4227393) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 132505178579145)) (.fork (leaf 58384681) (leaf 97318390046765)))) (.fork (.fork (.fork (leaf 4489723) (leaf 4374829)) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (.fork (leaf 56630687899719) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 435992208065) (leaf 114912723574861))) (.fork (.fork (leaf 57285435) (leaf 141304224686273)) (.fork (leaf 62125695672337) (leaf 16079800114231795843)))) (.fork (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (.fork (leaf 476933612333) (leaf 48934106603593)) (.fork (leaf 140204578889951) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (.fork (leaf 94018647187587) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4571523)))) (.fork (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 4342099) (leaf 4424185))))) (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086)))) (.fork (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 1163737993836125587323841855574))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 44964896879) (leaf 44535523156041)) (.fork (leaf 4440533) (leaf 69827243728991)))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 31339772813353))) (.fork (.fork (leaf 140202833862871) (leaf 53565813)) (.fork (leaf 4424177) (leaf 57465681))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 7194383321030331514884)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4489697)) (.fork (leaf 732911281978543932467369525284) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 4473237) (leaf 623)))))) (.fork (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 53330676293661) (leaf 121510062301325))) (.fork (.fork (leaf 141304224751841) (leaf 62125695672361)) (.fork (leaf 123709622509781) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 444985893593) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 135804653068499)) (.fork (leaf 457201197817) (leaf 647))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 69826975162455)) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 4473267) (leaf 575)) (.fork (leaf 1168683104938148213610415063128) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 4522451))) (.fork (.fork (leaf 70926889607261) (leaf 117111747322053)) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)))) (.fork (.fork (.fork (leaf 4972718) (leaf 139103322218653)) (.fork (leaf 53008689) (leaf 53330676293663))) (.fork (.fork (leaf 112713566101581) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 141304358969569))))) (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 45636067449) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 443643552467) (leaf 136905775308983)) (.fork (leaf 58022805) (leaf 4489725))) (.fork (.fork (leaf 66527500738601) (leaf 53823291506)) (.fork (leaf 641) (leaf 128106594902153)))))) (.fork (.fork (.fork (.fork (leaf 123709890896077) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 4325697))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))))) (.fork (.fork (.fork (.fork (leaf 58384693) (leaf 4588027)) (.fork (leaf 70927023825015) (leaf 52212482138))) (.fork (.fork (leaf 631) (leaf 437334549187)) (.fork (leaf 121509793800269) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)) (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 140204578824383))) (.fork (.fork (leaf 70927023611969) (leaf 85214097530891)) (.fork (leaf 16079734143533146123) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 655)) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (.fork (leaf 56628540153895) (leaf 473577759523)) (.fork (leaf 583) (leaf 101716972740661))))) (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 1223161534422098876556561989742)) (.fork (leaf 56908557) (leaf 4424129))) (.fork (.fork (leaf 48856629288) (leaf 46734143692805)) (.fork (leaf 55073325) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 70926889525345) (leaf 4506055)) (.fork (leaf 16079778123998781467) (leaf 665)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 141302345244833)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 131407143526567) (leaf 455456154355))))) (.fork (.fork (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 121509793341517) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 123709622493385)) (.fork (leaf 80823433846787) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 1104319288879598739917588643902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (.fork (leaf 54532587) (leaf 1044890913106887354177939357734)) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 56631493189671)) (.fork (leaf 55401045) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 434515632827) (leaf 35736342732817))))) (.fork (.fork (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 141304358772929) (leaf 35737416605737))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 139100905971885) (leaf 124801482793059)))) (.fork (.fork (.fork (leaf 5014110) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 62129453998121)) (.fork (leaf 54494462076) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 645) (.fork (leaf 53778831) (leaf 29140078370853))) (.fork (.fork (leaf 4506061) (leaf 66528440279095)) (.fork (leaf 138005018599603) (leaf 57645927)))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 106115691323553)) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (.fork (leaf 4210987) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)))) (.fork (.fork (.fork (leaf 4489643) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 40669405231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 52822711) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 57088803) (leaf 66526426865737)) (.fork (leaf 123710025179351) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 1208304440598833875861399470184)) (.fork (leaf 56171187) (leaf 45501833335))) (.fork (.fork (leaf 443509318355) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 4555181))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 69827243532351)) (.fork (leaf 1084509830362490931464203714614) (leaf 639))) (.fork (.fork (leaf 439079592649) (leaf 1138976170883411369896697167948)) (.fork (leaf 4530727) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 136904298930377)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629)))) (.fork (.fork (.fork (leaf 436126442177) (leaf 53330676293649)) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 4456879) (leaf 141304224555201)) (.fork (leaf 123709622509769) (leaf 138004616012003))))) (.fork (.fork (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 58383297) (leaf 140204578889919)) (.fork (leaf 70927023743073) (leaf 85214231765019))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 53332287299617)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 653) (.fork (leaf 4456927) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 103915996995637)))) (.fork (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 55056939))))) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 58384743) (leaf 1054795642494563965795006758954)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4571537) (leaf 599)) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336)))))) (.fork (.fork (.fork (.fork (leaf 112707257376845) (.fork (leaf 4456943) (leaf 53332287332425))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 70926889394241)) (.fork (leaf 85218258313243) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 56138415) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 69823350956087))) (.fork (.fork (leaf 54122937) (leaf 53331750412365)) (.fork (leaf 473980461859) (leaf 4440493))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 69827243728959)) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 67626341195803)) (.fork (leaf 4358451) (leaf 136903762026697))) (.fork (.fork (leaf 89620063739907) (leaf 4227357)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061)))) (.fork (.fork (.fork (leaf 58384669) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 41877512257))))) (.fork (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 56351433)) (.fork (leaf 5218911) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 476799378221) (leaf 96218744414255)))))) (.fork (.fork (.fork (.fork (leaf 141304358985919) (.fork (leaf 70927023808625) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 15976151900248694787) (leaf 4522391)) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (.fork (leaf 38655893521) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 4489627))))) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)) (.fork (leaf 1247920940039705221737177612408) (leaf 4571563))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 61029808365607)))) (.fork (.fork (.fork (leaf 452771472107) (leaf 139103053717709)) (.fork (leaf 121510062301381) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 4456919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 62128917192783) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 475322802985) (leaf 4522493)) (.fork (leaf 4235779) (leaf 1005262323854377006304043515926))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 66524279119913) (leaf 53746059))))) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 40133315338245) (leaf 68725987057741))) (.fork (.fork (leaf 99513654485043) (leaf 4440451)) (.fork (leaf 102814740209691) (leaf 56711925)))) (.fork (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 4506023) (leaf 58384695)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 70927023825007) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 53401953)) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 140200551833775) (leaf 124802288148579))))) (.fork (.fork (.fork (.fork (leaf 133) (leaf 1188499817268455153417690808416)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 140204578693311) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759)))) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 70925010083873) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 139104127590573))) (.fork (.fork (leaf 734096635537178628) (leaf 792339658304644129070137147424)) (.fork (leaf 4456929) (leaf 4505999)))) (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 95119232573485)) (.fork (leaf 138004481400955) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4440549) (leaf 4440469)) (.fork (leaf 55417431) (leaf 4555189)))))) (.fork (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 16512123694669062235) (leaf 4456937)))) (.fork (.fork (.fork (leaf 56335047) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 4538829) (leaf 139104933028021)) (.fork (leaf 123708011454621) (leaf 472235418401)))) (.fork (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 1134023806189564056888371396682)) (.fork (leaf 140203907735759) (leaf 4407707))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47782756376) (.fork (leaf 133606166782051) (leaf 54893079))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 4506027) (leaf 140204578791547)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541))) (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 4972590))))) (.fork (.fork (.fork (leaf 432904823479) (.fork (leaf 911196409186092210184164016176) (leaf 112706183602245))) (.fork (.fork (leaf 467671458581) (leaf 131404458745903)) (.fork (leaf 141304358969585) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 70926084087873)) (.fork (leaf 85218258280459) (leaf 62129722662957))) (.fork (.fork (leaf 48933703852041) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679)))))) (.fork (.fork (.fork (.fork (leaf 54155709) (.fork (leaf 62127843434569) (leaf 4571553))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 53689057392) (leaf 455858856691)))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4555249) (leaf 132504104607917)) (.fork (leaf 4407683) (leaf 4342045))))) (.fork (.fork (.fork (.fork (leaf 16476112489837125755) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 4456895))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 132506252353741) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 4456871) (leaf 72019286777859)) (.fork (leaf 1158785629216065251710269030484) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 53385567)) (.fork (leaf 67627683438643) (leaf 141303956250849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 138004750229731) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 123709085573325)) (.fork (leaf 931005867666333557035696324664) (leaf 4456951)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (.fork (leaf 16084238292916330507) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852)) (.fork (leaf 57809787) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4473305)) (.fork (leaf 4506059) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 841863304062557166928214507588)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 134702859460661) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 112705378295821))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 66526963769429) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 62127843434573))) (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645)))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 66524279136309)) (.fork (leaf 438945358537) (leaf 4489713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 107212249784323))) (.fork (.fork (leaf 4243741) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 4538849)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 4440571)) (.fork (leaf 4358445) (leaf 4555237))) (.fork (.fork (leaf 4538773) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 53221707)) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (.fork (leaf 16084304263614980227) (leaf 461630923525)) (.fork (leaf 140200686117047) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 445120127705) (leaf 53331750395921)) (.fork (leaf 1242968575382764907675556167798) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 70927023808609) (leaf 15971647750865510403)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 577) (leaf 99509359386645)) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 46734412161093) (leaf 133606435217507))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 4440501)) (.fork (leaf 53025075) (leaf 141304358904033))) (.fork (.fork (leaf 62125695688749) (leaf 4473303)) (.fork (leaf 86322064891931) (leaf 106115557138605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4555261) (leaf 643)))) (.fork (.fork (.fork (leaf 53762445) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (.fork (leaf 4465183) (leaf 140203907735783)) (.fork (leaf 120406926254107) (leaf 464584073995))))) (.fork (.fork (.fork (.fork (leaf 47380054034) (leaf 125909316690019)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4571559)) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 70926889590881) (leaf 85218258296859)) (.fork (leaf 136904835899561) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (.fork (leaf 657) (leaf 33538661785629)) (.fork (leaf 473711993635) (leaf 103916265447477))) (.fork (.fork (leaf 138003542139035) (leaf 112705378295877)) (.fork (leaf 1223157303181730225354450518126) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 55531042086981) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,212692057483930019773614647058216423452,14183886583664673,7824188272165554867971133510,3961659608259595000986059673672,7850784640197076709814669385,127596536630518583378,116292382422731106390099,8451416384296620163979120726,8451416384296690532723298392,559878120757257931113495510918467704,212692057335377215059296949878408515709,122368679916897112207,3822993396831870252159535779984,4001278522268382470115626193041,36775956626,38386765971,38923702420,40534511765,43219194006,44830003351,45366939800,49125494937,51273240730,51810177179,52884050076,53420986525,53957922974,54494859423,55568732320,56105668769,56642605218,57179541667,57716478116,58253414565,59327287462,59864223911,60401160360,62548906153,64159715498,64696651947,66307461292,66844397741,68992143534,170744811695,8653571245969781760964746436682851122103324848,7906480082922088715788587185,7959673704428847937534136498,1901354979508,1907260625077,127989809984170758327,15624128417435842,15575371702440131,1038482444534174224814278,8451416384314775299976958178,303476245283290184458277095,7824191961514369609881456872,14334971185565930,1761687081197,65232436786385990002377797505266,146848911603,120541450484,146312696053,170726461686,150605435127,148996395256,133428187386,147384996091,7824196683880852479526670588,64115557366208791591405985304834,129132171524,133426352389,4375831382142020225561450944469655458055,117432083801528930577,300707184748429051944805687457021780546247823656,1344012992422486294958008871585589908982561201649193268,244597424051107799771622916636940865846,252573684006177816238196290913606439223,8153984033592630577723019578,89161234958923429303961611988374793111188594626881,281815158975264327168581929053797486914,148461097283,146850484548,150606221638,1840079802695,3644632100508856551023087980874,328339924373105307060460657119346495819,15324652449206610,1797660381525,1803565961558,15320253865824599,1031704150026294503215454,1798198038883,1798735696228,311057201673539447808240220712296157542,148997968231,126769088193474859369,1846523040107,1852427899245,1834710438254,15223485031092602,14634074856264059,14682453367886204,1786386157949,14682447462109567,337644682622688423273093138116352283009,121467801659600867714,15474204284391811,15421421283807620,123125328636371276170,15131114779873675,69235813989854400959545846600077,119089606531404501390,126764729727234609551,38682501290526603175637321275183071092642197,4721985020816235739213540194724495856025,147386503578,730416145139295392617681729139864373028979547398476187,70581075010332554258768285503903,1051739546661867618931107,567179788214572678761046820105851307,3693336544184603053,4615343940339763719919879950766,123954087878666981809,133428318642,15175076990783923,28558890617733658046795812816556483,36696158793655678447705921443819323532612046,148458738127,147386438096,69927305056287634861903425376722,122296565148254540244,127161046494980149718,1051739115552189626388951,8615850366254026133736362456,8398524109233535368553402841,8345329897430965788102201818,36097637999397633883202413912137470817964507,126372767029025149404,8371927150906203168004215261,305740289611161949215212099532488085983,38682441475266792854423040603865357403099625,4692738435204877347167925724912043528687,1051738754028333201691129,8451413137669663191098036730,2003742097826665201880670036961599782556155,90989004122520579011121121537226811674958311461373,15527370857255423]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 162259068253233942287834926634725570824432521521019198075483637606537604556238219121753532387949266963725891933268284998380714762008261588511431702057057045923730882889508173836104075637551597133457675967299183185884753214158696226148196376655428222650371054170628144072310815320135379650706469948805756223880986392912216732903015881288464451419321905278460615262123729775928414352189395783706175695302655202602531971078872428621369993434106703372245302442968202184105107455651457089674822129912047927295872875795144767460554256926522223882263997625569234245349411467310681797063925068357684086629980731282040241578018614033977876851274075341741446848481961903236090286727903003486863959491997961149946121875002617929369305820878978875986444785596997013214541629766520278591230289116659289973094185707034755819700215882758494337482370368843186350684471441654869719094720535866250273770234485520124459527091133730630403245400635309241688642688496694236842064302614173288443003227221265597434532953052430854102118563265309392014931146447731658406739895676489577025758691915185502323104236109208006652006853437769826197305356403232427914936894030510766084483355296742960027992116997027653412943901322902093509617911950799248084570327564465173646196534918027230149210445212835499182095422510253439543641913493779374166445824692043223016936811762355963678834784817872715753481601175820827618587151680189000023958448004294800853232660615092830167014222959255027058845189977635705766722245863446777821358947970692165116880169174967029080332122283874531803482552134699706864354906456523289938842293823743839733537441056888564060588370353903327779141683550517875360387586123641650215557439269566006860053091511604563571789513007657961586578678643109004636725632794227298664455545454127661017738494761841515164259809134136805873786734617264653848026223658477657954524876807035527306539635423254961182445878813089632082638700672068303208278158129822658011161646517906858541303441989131131473190538922947115967509109634444542564389478140788845443555558960250765807020667819216356015986809392056246937471886300060257959565066790255616593718707706257067652520646592481716813272890547388704191451913498827402387393535961162249599815839323060437442945623543855053620495381452791847929734147348490016199556246253595101647232989030601284138660886452816121682897609492429289995129356694933057497213929498857152417273783974325885652812754736913035601975098059170127187670904225998032761606647052091127630130917784798332566159512840864302357761208746969625462528761563376866767534766541062776220051129321557559807023366146731938717094820777265688043299196510953144693786935146252388036868056896754100727052907257198205596892757358057116332914296381761801671959217009315755673166156776520823431783838962875044218064807189216381152613822545560774954678972782538452808554216651759027403998987441670111861365692674746463722172903105001305228309536538520832967609548566753028103171895461401237563688928876122352349205664387031966940566747981937703214413844847255957080376948027566100670198676437514234668363165623801419387623829976496492082311926287131545891753229853195045772678739046289170062427911809240866026543235762555318693412987579274746100063533899154750051530777330977311918312477623870890798307605094819662586185807206909877350060025711344269964145720564011226816468974943597029241507999760383468750398230389108547488814027429585022991125251430175487867433630883165684498982)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1041729071504341245628932,121503834854666342918,126764681347112178183,4971874301383395579727426818568,124314230557874655753,8451413137669733559842214411,121936281575574475277,150607008270,127161042247548441103,3367337155829698736964179202576,20402606617,1870148243994,70581075010332608579074835452448,15623750214062628,145237971500,120674974606304743982,69235813991036703948119510979123,536111811079938236053994365819916855,133427139128,11374692336923245319910532005471452449430049343,14730843690865216,135576195649,69235815202176403069772645077571,69235818830280045900932190638662,147387617874,15623756119839319,121900248380509000280,4179563652427549416711757435481,329669233399475295934678516137870135901,25962682735907564155162430087795301,46710264422,148457951847,1038482426519775446143604,24015571421208787734643801228251772,1798197318269,1785849221769,1845984662195,1038482372476579113145012,1845986103990,1857798705847,14808364562631199524194012085828302203164725951,244597423456874819511891398246761239232,1031694024579704590013123,133425566405,30506536735829361033118341839622856,36843219267795362675362925625846765180785367,30506011840789485154589468643824349,3070233959825051595828614075108,8451637450077511537241461480,14836409692426985,7879807271583125421563155188,4991683760158820886944415486709,25151445798269497118827035401327351,528804518394070457667256118086308611,14183886561088260,128386078372599272199,67037232481264139153659410846491,66819355034349912225277164983068,2519635870637948705528346690419433221719867097453348,15276268031677224,8345251977951424170941322032,8318655609919902329097786161,8292059241888380487254250290,8238866505825336803567178548,14735224557114167,1377623211850386526378156541195948244702015,283144549279841255679351079270186554176,4575714142308998702820921643841,147385455426,559878120757249813249022404493906762,135574623051,20317618562148565468963339541674616251236473970024878937,4338039321449963725856814863194,3961699507091521129016755229533,4337971620718603565688125330270,148459983717,123918058931033346919,4912455596463784758257938600808,225978739130287441632479847558395630445,303467979844908465599124338,1535223380142029082566175331187,8451637449356935600889205620,38682441475266792854423040459743572257477493,2931588308253025844315112641399,29857420400348812579478538015904632,27585869709377320450984302746440571,30506536735829361033118351235912572,32778473654423031971094801163096958,40891873363221060489675868710015871,37970849813664483375029323816407936,25962603507745049944881226211824513,29857420399141067405525622757692290,36348603640773775629367404450026371,24015403004543931401038843736167300,38433018487753313394195782588405443281425285,25962752096817538778953089885311879,36348613544294089912409603643020168,32291319492581300620417374741435274,25962742118342495460176383590798219,3961659608259324778411347678093,4912437462133768681051288769422,321692972949234104031969997296585806735,236621000826574076888484617188686304144,3644650234838908665829292250001,3248480404358026903089244672914,3486193907448872446047302980499,3644650234838872628229737812884,3644650234838908665822849799061,332327446071478709594743429250420478870,3723878398533908756916214698903,3723869935610413541557664486296,3367337155829698736967937299353,3486193907448908483642564023194,3486156430305742534773857850267,3486193907448908474844321944476,4991683760158784831759117456285,4991683760158820886948710454174,288462110706147077643479683010251002783,3723878398533908756920509666209,4516285765982939033116906623906,4654951975344502349295367426979,4654951976229964090230272889764,4753999269073784576075503768485,4753999269073820604872522732454,4753999269073820613670763238311,4635142517454610866992379990952,4635142516864261006841076126633,4991675297235325671585865274282,3723878398533872701730916668331,4120096588261364548656664417196,4338039321449963725856814338989,3961659608259595000986596676526,4833217762395335503445597885359,4674732419752592854441660257200,4753999269073820613668615754673,4753999269073820613670764811186,4912455596463820795857493038003,4912455596463820787054957564852,4912455596463820795857494086581,4912455596463820795851050587062,27585315112239720600590357585597367,4753961791930654664802059719608,29856945013239396743135804331037625,11107018054345552226680508951688139331301643196,27585275498158020602459598824805309,10883939814321707678706251463424657362205643710,117023070021413376960,958948245615970334413761,36217417392553804222341521773953453228397506,14735242274247619,1762224018372,1810011362245,1810548298694,1834173502407,1881960846280,1894310384585,5486784809631421341623958737866,44785719597174923942692205560665035,44461201043516497215909049540088780,44947978874004137306083783570953165,44461379309302662587322272380752846,44785977091124784314196519618745295,44786076203709068153779755927016400,45435113311025921607346067968168913,44461557650050641426996599906440146,38803181887362579871762539768573828396356563,2809474243933392960460627292871114061386708,2885697494123683176276423204935830140752853,578212081861802091551879200240178134,4736722380576216223084564762222084166615,38803245693227757678421519636638503999542232,146312958937,5397653126802873961831221793755,44217812128272677170821682524656605,44217990394058842542234905365320671,44218069622222537542325996582736865,44218049870799285927118155486925795,44218168734806821381909232891007973,64551321932919595932099828454376,7883151592712914041070687211,64987084078827173920738530923501,118260847289645667311,2836696833287068037537697261465655518303217,145238889458,43893293574614250444038526504080372,43893650181148394655126076870431734,359576944572955039761373216648038552568,150606681081,150605960186,150606156795,5556109451831402637018309694461,45515886342906384077954306606961663]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 995620987721020174208271284003935361999644676089473891901324864017084514717560391555301745815695611199087574059157136447269264497783645074059696148525654159352251205153615290563377227158783983988640555962599952115460741487332416678196076083811049053931106071342532072572501741092873537339950490445503276451323605898772960246128899419279017268977685016791361790738394546774620971361621448490008336985824460367312956354086035818340218209382958341981544570674809336152240179641243727785830833350082192767116592929880773568277380334085129281808564885120947453087649030796290585435475163823247384974552439285849875114456279314330485007004030429337961466189961940547783070458076026023229515533524403554752190942219588174642866511087188078846600457845513987772915127369950571889397389320565213741908537745235221577852869523265475764331825895305380064429594492617077808893533997201664597357545021352276583438024499174385712291304039639633135483989926129844002790240383211645883770283568938809716462894912047971788316240143736225542495264226166451263537626792721283970074179788774963547934544075826017793434954815483775763961237577486229316920233700160302009503170436772663802798617302874588585639064499977639921641531375814738462557944047149452774312038864559105070940140144892147800935300354312178451215907790558905605958343456514739215137298616614225173906267036205132755869698550145003569483173339782844375619440979495880764809901869982559448397811786711553360009933725379444044000231745139451453233142952639944581118311145513765655010612395750416202625421455136406679657770752446683837551425662306768220999409158691989233104300642806519001524945515786093324132160791624246192272359834716852244357067433168170079067009203919963309723696581007863262681383512838660348714937937003759025638283679720358418784916689523128374535866449795599423772210148601442326901337614463491105771887890221228428332662890356750633779211530139461655629088214480579500261518222006442911372516349496515704829031515208578057164540143888737122528793661289984947381471369143683615346006122964355697869178359277754152169251789784084553747942953524598455063565143719000695082175899356595897979259536533409027607765349728658932134445258271486140499176932920531425050007313382968152136333647899977936028676048618442954997890248745840289888982501328502989943649118556771135235567614405201096195150108432698226868722701360067929253713556203153434241777439720660365681652582264147555635528476076591032703460920703245320701069083204883743096462861465149293905344854558429561840144280154035462715775758628012906314398305477289281737703802908515838882656668344559647510434417291329297923992301986682234900834745008830851690185257074617975695293678762747069577283220214890572340597273731198550898736735023272195610164086307976399253156674532989292155228421854445429445495755547282119185789394793523126841819122815659061882429560500760261711829341522187484312357152583061031195515381105153481763920668467891498847992410957784555863236978319121760676358640309417322555517232071065986438231299955496729807962550746917804204453754065471869063468829052369404983805817507723872013764588178792010441307068456687608048007631419802716079958714114675894757000010422468314905439282334133190477495594748548510147953617667430446109096182140816280516861700323618765231132685450146086458400628139513463143914543247417312196435133777512662280809934517852438500815303657455478827001912906323837999906072901132862376994357675279227960321724171637265627162224745504798684915571465179455779723776184060310803891078585817700650360383359343729829685496127084101973078385735523965418484260298559395305700107463779734486587823199638674171669452968206053510103529842935464431676347418193184427646)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [45516064608692549449367529447625729,43080907650892724086363831092515843,43567685481380364176538565123380229,147386569734,147387552775,44542588175880964269109152603313161,148459918346,148457886731,148458673164,148459721741,148459852814,148461032463,5476881289317138299424765744145,44867027501375695995801217406473235,44867086978116139380684467528078357,148998231062,45029286778204909359192795416761368,142014452761,42918648374063510722972253082227739,4482841781572202090898263411151802995740,125539552712201344030,126332283006326477855,69235813992955435547764557419554,558093268712135992523297119877665828,8615846824533484254498001958,118693294010553799719,119053577582696928297,123125280256248845355,36843219267795729181776880734129774940722223,554523564621892117937061686239761457,554523564621893003380777224298435635,37202557447264359055945085551459665806038070,124710789224084608057,125539504332078912571,4586521565243464228630873813984763253822,125539552713275216960,4586521565253371375722615702271308928067,127125013299914675269,127989761602974454854,119053577583770801226,119089610778836276300,120710959421247788109,4391782442639703435405962617536236328014,7991968198422224904444122192,298652494482745976682228843953092990571804464211,120711007801370219606,120674974607915553880,120711007802981028954,8100778310805555430850565213,4453598765664926688139461968050586981471,298786750894781312776087301023970678516867601507,3049092192575986951805936803254530428998757,2967424424514961720574726897470906058249320,2989202495997901782236382872346539223782507,3010980567480841843898038847222172389315694,3021869603222311874728866834659988972082289,116589481824094393459,368213356108491385600665750834849158261,362231830127459264172598619063587607672,364890286119029095918406233184148296831,27422946894268903300566948704785537,304413576891686011279253352534727824516,34401264526975211570229864595395718,34401264526975211570229864594412680,34401264523347696187571036261454985,34400789154372610601545474997752971,32291636405231357677767748917236877,40080557174451183692190109838808207,40080557174451331428278888808518800,36348613544294975410179332346221714,36186334530542978556260243550868628,36348613544294975356125141701498006,36348613544294975410179333151954072,36835133924360283479665662222242970,37808897577396936539983683141571740,34238985495089327314007140776121502,34238985495089327422093531833013407,40729594281769365617581106336044193,40080527450592056827302591338058915,25962128096456232452716146101064869,25962752021863695240988312292725927,25962752021863695186934120842269865,25962752021862809743218582783792299,25962752021863695240988311486993581,38620203875945421084130078857467055,40729594281769217737377141439009970,32940435828060668482454060588438708,220661827365028850651958753277446886582,4912454387537766925862673224888,2983762629694529639861422054052716298441914,3005544026357473576047363135114132470994108,3049100169323353699370675084865398802060478,2983765954874533514385707160238499305460928,2940209811908653391062395210487232974394562,38803229741518084215638617454737763683701956,2967429076082324593615180072895991424292039,362234994638955640049776236956856423626,2967429742644047912125308513112351477241037,2967432401262328468139465179081774431311056,343619473387689757902320179812118107347,352924718474519649561100486637339088086,3010985219048204716938492022647257755358425,3021877579969678622293605116270857345144028,169496124042916973231889784417352586462,212681753306747125441132805437084669155,730416145139295399929084812394907570286338637953078507,11846254360048811388474626154829040,843989338868528911208850735847839681844467,2447661063330048512720323292452462393123468067575030,528804409455347000391673335494317312,8533844406189608695457748230,28558850972219444088855929193075979,37970938956228087074861534895805710,1051738321682768973370647,528804597647620858738891322686543132,69909257002875334939249959605534,8615847119681389467405227295,317876188716927786579346616863273541070505809184,32453915548341664379848678221157665,68344497162750221343874805241124,38803229740869007490613434010052008860882213,547040583443329916317192619717137705,29856974733472189069246165476152619,317876058045839865010221306329915910777189340460,20712692780744164335925710795392795727512905214205203760,565232676908339335781865885956937036,536331906920242107869504266342077773,64551307423889227499460477687118,7965365632212630103741273424,19784816082871076842146407050187317514086536014458885457,294727530660697362599226064167700849958945133906,8534839054684247048303482200,70580908382810644895949970019676,40242687687381390667784776989447519,559878120758468183801602772959040869,1393962083591657975272665940582864705295719,366887455121130308600791643515655132521,2989207147565264664949718650439538203858285,38944752140164938215969236926338415,298786750894781799593531869921193022049281185136,212686864563100137711684613937781183857,559878120776602071095822210579633522,3644632099475280368362979759475,281815159470450015470008697354968143220,44866611522087620568610942036579702,297767842768886324823196557418796848503,3054503473742471415717310954402604396942715,38944762012252738395109119047931261,162052959838265000531705310262532193951332410716890424841600,8425041082045989695397926273,565394975812547989158280073147684228,38944762012252738395126713922524550,3010980567156293577258751758876491555902856,281815159004983351772886099363722728841,8424816769656296485252339082,8478009210553350222332925325,112692685562221422453917425194896618833640752834509375247127954,29856974723800044138097053927773588,169496773159262127252953691915801761178,4333808419854371565697646094834919904669,1041729107541934894618016,25962752021862366913267822138201506,38803181887768465757996441042413848699213220,29856974723800044570458011318130085,534546619115390786363969666827425191,1048517509358860717888936,536331906920242107869504266342077865,576495772315336434556851234006439338,2464386533532305848337957360035328408707571630740909,38803245693227757678421519348375142498997678,38803245693227757678420338630653635521320368,29856826167367962137818616701556145,69909253375505382526183864833460,11419244798079607619054818774003908577789777348,45516262685145530441803490733233605,28558850972219444088855920334706119,27585225986601521151303505958016456,329669314529093158654852810641228862923,227086119760386091196480859787469622067872704527258325483324395479508575163853,2529427459355003072871142133728968144494813825045969,317876188718921790901629089601302459705138779603,36348613544293647100473243922863572,36348613544294089912407404619765207,570911811031784087508575155484431832,4763902792930310916362976630234,38803245692984348953718776250015560152552926,10397712945570617615947055018332961264727055850198551074271,4736716538915394298952778425544968345058,570911811031784087796875900380321251,38803245692984348953718776664379711219471844,38803245692984348953718776105847593370555878,4736724327756878534389210805982197093866,2967432401262328474184094277154920304842219,2967432401262328474184832146917868686906860,570911811031785120832488057880516079,570911811031784087796805531636143602,3169280043742926342063968490996,570911751599765191739505286534174199,38803245692984348947671785824559403101492728,317706100406807843828518506391665481209,8533845291507447745933612539,11419293827322253826093745420911149172354455037,5546280896577899459006290204158,29856974740725743986883362989512191]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1323372650415781037282517221359951105335937429599392422271451158129850145513446993490518762324827099686255041001470496107250642350143244403181275829909896992042214034520484916802306031814499888695009415874717069862461505246360784048561513649588531925508126004537642750484663559967540602264242515434425205504100510072790868528087611254853878254769333813998996682198709205391930932830400703228571437428259418930694483153267550633477640436074558399917517989588980742421372304209931455615642341123300984426183118357227291334233252300552992395854533887895879475554732480787394437288835879305456295002485401264456602185236736871228829957884878331502304176445712043594048620344548524129367963931595299945905865185737373403105662218902176020391529935546327631194859532506066989002346141580833454096273035968673642106338453428318188624047869669500019643721549320634392883946182573190272890813470743929492989268359974780761839998381548689188881761008584172723529005528853364928146519345323567856895099176833065955145399608941425239663802314868627295650768942295008809906218645559674034991876791782358458337607771577573930757156544970369472555546650518112176273115394989644720957907343343841457726387314744533459807791514076140809183428549812054188534841635576631301054070785853815497974953311533679429348985468713380830230137728393187105057520256740714984278340605683980490990717303566766417023206367625690722531037733836236445590709745478127743093260258393634897371078992222911479704760839832109110844172473327633750162381979280772477262175366771589543196669448548158568972174806740297299424143587966653842740465060695142482007986447108635695927779201022112655122257933943888044183255027625497859275337721293229551672114061248109812373920918494968902462484493347849744163462137370789594220252479891273280849206248599520531408878305986603077967422868044150132772562219187094252104916832629801342230469506300872897317032210927553051534049021858178059915094116934131654348072231422896221084850269491146879996076676761288725294721996119813684495631871868753203488074482201105375921082923177637795979976977682553999376689034351997666445977891647329808726188140500158647414321600814000876852177744867812757082630327411497185758844722772352936009030416469713985791771168445992408250594126327726610448957647012118732877614388043298862222956127387757137430037155547314629345389981490429977919525041535522029592860416039475305820796915580810394213904152058860478913510286885393316184591559750617686296866987394619327780250260530338930534063353272057663536928189332584611270979287685744005414218026506890534648438728354477573695882494000307947873243456791675341868060365398906375403732529739023351435449994869271334341683746950913678151934306141893141715680662899462944270355208396401854100748875603205441603159026119171368148370688152802700145976219804567214049324380500880365681639916440506439881278383694132120018170269803437974756327675915379801924818129036295509851662885722691481983463668538480236600007383502151516786639600024468411450536677467151359104851016027896035206218025643533172669390868356118004790437737111236479887704491147595454501027983561671556361537715881363843151663235068884874186207110707840027123201266650967916122674832957850772120709090144902131369325535592988925708758573899700721717538536346362452970135673731229884621182040645951670731726959250975312583939959537235791627732052275228996242601213596305293825284195230266017486512759328895833215499670468472558404787240283725129357959534454809093818590670250397370071719521976386307925217233560879270605473204713959015696261176537400967006269543669650719658063830260913391107299514037701994)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [175401517386083552689561918865833988542398756394500,111085747517962432178375463102555456231118549840726582411826697,25962445012733952466680137309918734,40242836246230734011486512979809807,4753999269073820604871717426705,24978228587096913505244571033519473104657421842,40242836246230733993472114470327829,166441856432237217077521586285464701219648405633099335046691,3021869602897763608088399082635996689438245,40323728131241499334022461970912814,34400957517845468795921689612588592,2314082280026759870725047651201911092254257,8615833542823565050775148083,64558970806875445844554490680889,24309206231140994860516101056755233255442978393,69909260629505039908664060515931,5387824571549370783819202303580,265863530837507261644136817027384252013,24442983462457586809747188646730808072246564464,29856974723800339592255804840253052,3644650234838314113696827479678,362234832528289651517136359332399617664,3169205088866370713557492831873,171016477228976841759141004967805972134373533783682,2967430406040942752696154964602677319800452,13364845814587690340936718302864637510997961252926511748747,2967419105087613117273942953059006972073612,4736724327786591513478630894235364529809,8180580401732247608327214738,554506273035526762797588609878529684,367550121552175152984178522314863154838,6277859095411165738428906736566172373154893040637814347416,52141868038039761090960230903975272455339562733490357613238630584335095780192917149,559878120757253355600389289494288040,37212167762996407835445112244949167908132555,4331966614783264034478430706935990949580,36348613619248818948144110744540877,93547211823567016050057733042921903520351226271441,36348544258338844324355649970378453,244591987919657471765626453498810242774,244591987919657471765626490882205587159,4736722380605930410362078749169836005081,2472506591164687157612164326887615296999139970193116,38803229741518044597930287319514127942457053,29856964829951874786206165306414815,2341300877963929563555027906858278920296160,27585275504202649700521749582059234,38803245692984348953718776574292325509273318,766338759793916995195297696270913834044454679795046124,2931567749430542671314674816749,297767842154857184857697456816582465262,4736724327756878534389499069343697639156,40242836246230734317731287641003765,218001829662727834747757170540064904950,1785882288252054406883970969004665204741880,367550365178822037176870511019734177529,24309140885626566414948164072607541318466508538,4736722380437556057614031569266182362875,428481767844603364439160446814824659198167429128414113819958163261456455974428975666943,2415508027308760672502751156978991743349081865295616,162052959838264197606868201504797179191132640232088420587265,423067292706539534474470527003823044730240889481808293154665278596957876604462916802306,2220494056119114676684422410975542838186584615763396160743710800582931438106282927664436188931,2257160703693135426237254433366911645085511046849383013255161328671310301502022988375737341700,18190299542380673017316146062906625246606994299699598442131083813424644590005592209978559905765125,18056800352635616137166457206271028239444325267052307644009393712935755857144302175602124775331590,18690921503924636317877479275290114023467003172126938935087421690257977338235429838890191644890887,18290423934689465677428412705383323001978996074185066540722351388791311139651559735760886253590280,18423923124434522557578101562018920009141665106832357338844041489280199872512849770137321384023817,2232716271977121593202033085105999107152893426125391778247527643279057725904862947901536573194,2415508027308756684818763802231373031927899413649163,48651431300070034291308322540175984086323560438711082169806249850591614756253177612,2204197768308438787994274845468267812898172868614068670738621676988096387708176234014969009933,2249012559787797481892180650613274132441305173274719268252616766873892776302969641551003752206,2285679207361818231445012673004642939340231604360706120764067294962271639698709702262304904975,52808830472046634971796215185927914729887365984762240203187023457634353625721575184,427146182979388924308570251200390193309089936663377630266204342273771343934780728252177,3432042893962904546710572056248473133687827579044947807291706908920606767018594961664874258,418950548578551164443639199236210247888465626437363327313938188027979044547874141607702,5897282640302169850095377143592578965527775098126884319979599304473964345136919,37572784663285785039942471425247932521977624,5899091891696502915648870440233339714087982441637284953792715829224087987787545,35121160727126480665307387636960690050033438656854180169588716164898617466995840015137368990016645426191652283970999134820122,3499585241927843698080877127535651929529808886645833846670674125136075043797738119042799387,570911811031785120832593610996782878,162101999695571906050335668609665989085008439890596707800866,29856974723800044570451415052883747,26611551472501694367971826265691941,25962752089563983969351706162403110,4199373111055454801342875604776,3169280052007283877461758482218,6261846796260282559124276416705869800409554815472612033322579041623878339237675,6301650326935610001301128942802606268734116372701425977211142586126598477551404,3644646609242095474844290684717,1354653332519967716377927673575917855554661165742148938998322992,2463368503631960424540161065240712939328191047243572,3432042954841753384121934962145154211858582474975419759981145762116606973694245799704237883,35536663516926800193920150494353213,536331471165348279415647501850351422,35977479111405070057770079892187142164682559,362235157135993127840170233060392802112,4437086614293658086721343985473,69691383182590831029883487754050,3169281252668782003083959244611,38803245692984348947674147368148181741639492,34401264583795167904051596503586629,38803245692984348947674147368062417686665030,24015393121575798863379501210179399,4912455596463226243725028267848,30506536734620435123429530490541897,36348613582981044359705234965567306,29856974733472189069246165207652171,29856964820279730161315023095764812,32453885830527166577005508574844749,10000222929788000868205740868023762666562516534114143495933485409258497092884426120919528247025038484620547919,20771574463036098655009667813742416,32453915548341516769867291525781329,1393956766192847453664284018181140706137938,1393962083348150193603015755314243566999379,126764632968600557396,69017936546041208619382311556949,27423036036832064224478404014085975,4536115777825355249546074101593,364893450630520635944731459762251274075,362234994638950804198923845641690584925,2891159294473837764104731815002640810055518,2967429076082324593615475382930757362554720,3010985219048204716938787332682023693621089,3169243775968373949579543353187,4912455596463262281318677256037,290713358405360494887909672102728216237387650920,81926266458623349141466973162188239827494290897998406221972417845213734267113929969759605388412230268838935107439,24665952812126450893228683673956215909283633009,418950548582169998516129976290258638038268512860446243700698812621990091278782881175417,48977564245186621964600786232623046607526409884005554112536189970199755036807763836,1930205678780233217126374350899813093753889772229438338344184109436000172960704333713815824694931199870,28558900521253972311823613499905920,40242836246231324739649037546198913,8533844848983805534306932611,15456547098571144417061601992639860013728244093286556413609872964431385684397543399582537624555808306075526,570896698239230686653231712162649991,428532049409575407898359973270074666718697001607488367375289509481760413547400213403532,52808830472930988627282540762890392899428641731259745599165237045600873823093233553,40242836246231619959664596086069141,292765026967612996204285703736433922618943444886,20743052159593553924651989815202131227659645045591210772551980369439615046442703988406813894101330605346830374622135652030463]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4724858246267549132080984557525395531067754403943298461727792431097312110115710108286510716226830246726549150358503194249380548026621240820302081511319057832377681602308455575967286386762148543298561834120979589694300275968543283444673312106545582135726800431853902365178298372756972243030998377788366162973472244051817380351597899844558603272205943409718192261823139408723312104045900805856805499969350682164048016424861071932727972466039798717832915140831939147837609446437384267920380268641252375791984529534814012547992203439089879981545948306462872048971692600837338796762860099257490081907142751563718981268058936646461010475400388771180716696950210251422639777700470139238237550067427285321164395129420424424979153760369160902899015497036523709079262645175364005927437161614960405585212931027334181701474907098644095334186987113468577818378152332587189147623403695317258183916631301103402727560951198832539877501834775705546572327753458376318223819110248179486656883905214378975024442698903807278760242693187811866957464448121097253366681738852246612356140448216353133917306804665584199520858953270042753016199934888216163043653188009272762991141667115184699018256234475154717281870152174683549008039514864233047816545737838268847772098452003156525336390904727210417401598552432946979507608961572150202716052343116961726433861348449414849559094371366791872063168994419645865685191745752834207375175872623557323919844072311564585770600139605279793993639636788482628391863640276096303649437623986002237341283741111414805760195157021253541833203030977310913846719595666568684479797289710357454832726136608808717205285943198390294556411568346918865400120554452575382448552315535231833614340372728278256106678250689918859341873235112191227785515732339857256018532619697019413119139650984076370092038330894776039836334804680720068567569767064323391394186381774166399918228910162928833512167263123207694034147291395103973290359560077488529232056809314304529180917287762435567921187696635012261707951925076470042964042442660373140957068119535900137245025230178169162468648260249656907140472532134721234467881144900801114589757596802073947591373248646996545599904550348824084121282571194509308784567352215451193057505693420980789196999057579840733917830313634442847887286792119054602785121301911445784615169648318617915226123827966053583473105860952376338793118570553454900353858641431756391008238097092199967479575789499046176028315269608799969236559609224446535979457989145444107740104637717448742868474414031118199976794040492947981625452884383451401224135809166639292834571750394005977085194479029251210485869506564606950273918759076685891759344313103822717348360250292725429664964868761687654910895048231101629456851264706426149491133429092025316264891909421647098775329473113552781760604793574933144471513692880130263201826759101342583884294746062258082056768633271067903966043586033488734767178804377432940042129616590842076503105197331131523701253935243269667531247606812008084694988948271531518966084780028102706025138930064334908282697557161287955138225165224975004109079246019746426324548340068241050754393979111070009565512742976508357745584895424326107850799475479410299291327828539722959222369073307184243072354932498309602764173092908798874727504693597542046205407451165862481631036566147086269651268307869107112055333292913448115026011675199428501427260536420212938400740767962786736162065570979847453160964625213088117751534960134323862011827651150867715235995827495848733640099428030687205898850712094660416644180681606247524863827155122428458098458101240)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [26444770862469269343077180191161330134545813740085603167232210597642423008709225695815438701120898222289929837813455808206848,3499181530922690817913943657040634455427647535618381213823858507236304370454006629138536449,230320499820086297352433762940942274431645543529477427579472492972206052421131968876378997674579972,401284403339866152420378273564338374159878411625795995699135068047688775110560829249551,52304903301343184135639702980325275781026237608669402069348600934176638595965753362,19784816082871076842146407050187317514086536014458886163,52814846235583993135026290303804219889134249664259311603469468448516641136199178262,25962752060549764136457824438818841,34059274306321745735348084319681205939488386986034798268294074125907173839070321285146,6446390438482255245580592674063466153550703853533476682260464566136489889601575,3049084216640055236460821452539610069571625,11280538137644085665926741493128881300747168591691749169194,362234426345247027546482342635132524588,1393966071032206892333433952576040139659314,2967427747260402916223941404964564476467252,11419293827322253657708513373811359311058049081,11010178381725551038460144660317675635588444486701069473850,2967430407258055697222784023499687776327739,329669233399483757972621903179025913918,2967430405716394486055687212578685037156416,24309140885626566414948165253199162035877812289,30506011840789780536677429768099906,1631361387635002802742304345586505555779840617553238083,2967432401262328468137103725624361966475332,5467038223854386411724591470661,271056403334831154789458425892093377566771536962162737277945263138332863797281715468212294,410815622592353273688566784924892387520649433421042801106901491143285354759552027957319,275034989226109447926701483877267944287575186168541519017468974953478139773381982472476744,275532312462519234568856866125414765127675642319338866734909438930371299270394515848009801,18457285694680664274818392536615583717088353606629503098114030752207620318352843973583446229489738,50650802452073607759558511685086929297018806298812623900234606311418502285430462539,33573607083265313467618218842975326212827785276271763387981121023472447767769019160652,34059274306321745735344792707523429232123392640889414096610889737581808071461610559565,231767867769677222361186332534174031711909129295208807087592482533133753692207223249410127,6140626952839967167040225541774899646875662800275769567843771883365594281646160,149014833714563472312384517931277847703890367364769876962422272100808201455831835591602972733227505745,27845538313493483692836307977000075234916922971804534850379062790456272224709098220856212035666,228109924679331043334668323822671753640540263164730346789704177830910118529653685072846255164594259,27569369745625607786077684459149458355993556971224811092983771881065848242760738880929998674004,2967432401262328458466435182585465026746454,367550689291269701597495466811256313944,27585275498158020602459598824314969,29856964829951874786206165037914204,40242836246231324685605836648912990,2285679207361640374795833686917381589152193187956360783654017164496888725793105040453536946271,200601983772383734989459049751810835769408929306720,36348613619257083251618719209003106,34401432944856372511155326750595171,40242836246231619887554211526121573,4697651889600573342479566688626641095719175474542629862418019304125246851688445054288357862281934246022060135,40891863462119040783928672781080681,36348613544294089912403003083102314,196734181878692968323995854476166862955,199141017445507029897238936951423518152067944716396,11010205320123730321662732990636512262117062784849701607533,2706087566719680980634855198963308071852142,170161873816160959698550340277606062193,329669314529127012267150834990901008498,372202663164069242732033835730715383923,329669314529127012267150881179784616052,8377999049422057367815827875714724980442405062706382600836467040242108518350727705125136952825974,123753639871529959629407520410144342982469174531547609462757071076448186314113522804474572621935841765706799228,3432042894118534550019856077601785974717526996511137954412614316030511534554255243471853702,418950548579456121424630377960018693077127390020135228435097861902315304153597417199760,3432043076265991560577490539622186354360360671307969035147867580879986676574286814755526809,244591987909753952336805178617969940635,28115298372679988869348651269321067268170515532490053465779689463507204335274782235493211936925,51141424387140639822342575434572594369766527101399997272113964541708722043212634270,24309206231140994731761874490338382261711116448,11247091950312511912858591942907414856668004904467965088403503618212,1037271335533675857883498521249697767874371168078369042821050757306908537104587464805310137648056802381258580662447,51141424387140639822342575434572594369766527101399997272113964541708722043212634303,51141424388797058945572310743556935776713013209988263425434857314947727856924465344,93547390332982419612670688378171710177963742697667,249905005610832218566351839765571737821,10878490091313312327099277229759835501970599845984818815721802668269,1027351073262290095415772855896210274418559568066714947338858734929581756543201804015751178990508264350310687938980,69610099752507343473773787819959418813834132988431494567352618308783737216258194494293481084405988789853083585016091482545,2568159390159791126361343934977350190562756558911484431636009800943006575364172815271287143678028909750332917193626524373239902975541878299071,37971087498152025915750356237785556,29577127912296192071757822121804858577859351084664677972370327535780026325807411822470424448595310638300614231476929798910806052419233580339919534536449602617639166313107116852991072753,11342700069861338008896930608149202793426880774962830025694375177617369648274783820698146779210153644186860953873169667040197484390188541619591688526590220799]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 104468271412356127756416190559369330637330531597068626404114383373792309368830952478914036535082562073891061288406416946730697402539498984539402370420680537740579641291713065439065784165928199389046140776384669303921617376579898937260772147407744424906148870243000198694187945018714450973042538044585683441213163436224160150882075989367729175193046293562719703652386202546343694065795526369512794401698003467083923562740153368747876462408358952100065332008556897603298434486238850389905126206740172503268925323235259121034080496074902894978053304709962085640028880759296668596978059008636579214931818287731355253411128820415193947223703525373908063193222714179128620325882418174755689590474648521713277054419059315683623950564586007406390152278545353022874625981581068845419325323854812588368920837621519652124888158682855076217706832348164983273017813434389187552439570555695312417179865609454145273228051526830152358486089958837361012802900721436742208614126452303727215494550625866404850910041194843925547975096830996814431095714844409103746656302446586239591939697623874726738321099499787479599164125355887707634706131085235824468699555370691376701963795490339826328584185379079531263047238539024493936652080373370882321377538066884925643255646459505899956692034693356581532429061320467518859399512343679949321613500257632482577928130113781871350915266515513030628568551321916143278910858786669672836818237773738436794251218465199103001512747356638523982222204125848825575221229422001245823299435502361230838730903427727692703076990189709621019679148962701337519533161106379395983214751349639339863565273892048305300472695086094074366627805060382436930383386278868097210252300503534321361182303824882933473325278559284835658687758631473067761287897844915024548668888339948403036710928793170438812624382272764217824973617463964187126721311252899115524252474288000287390073907727688430106463825921832920682492968692370353841424982614178206863248197661301502177644131193338541810347396883689215745712380148987003373733466059985637997048135553365591785114074138564292848948108194431377945248438357773909122302527275692331778702550507138071683888552857328079625852569961393267543077618139796462003302694919476936860146956534797403373036064670707408091177512914079464888544284055315589919694707887079315586219923843278549965963159825437086622187244533010655792200805447381873879110810818464304067923690192124288271718937331116610096755942818299246294748093821773328621248399134740431733608955786962646015363328995904848992165219386796563701249737959782044426557552367093407840056531567464025257623722570565716361223608269315346349693039723983597666827136044238695540094103960933038624305806171518819293024428217125426255565928451635021576536204083007187020647816773515447119743411420103367174957233912593241732368213620965118208183102014035853068493986529647738724435718194236567394319896402079617866411166420490181059563029586534604576701268309559856867548614967194908205505615675753377964925780080327555468490490632178707101903595082172730853766771609747322741427660817867380380325)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6183169650506246366938868555661725201682712973468553575231302803114620666518080,680997240125701917825778573705581650227746233312012394702764683951968112880864028586151376411833147781281316841036355,69610481463049934291502406301564014501286067191930803966269371108569126342988696494049666873141072224195433694371910883912,68944363455813062337321900326643691896944909975647448791467782760571662833700701605375633831878807402600373660430312250087,762152327664029068647158665135769297586853082725267525813604161701256731489,329669314529127011824483075406943394658,2568458484427933008189852758359990904115757091602612596363696407801674026838422232168117121701318669752617144741120396819370065038260998085631]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 233668052263356007317755939036866844580080422032260935393850288114184821343919403254155960207754430944537743760961506872184209485304995677339747972495772629778457648083440935073619917734925973885797452327107271273321117698988239356370208886121512438904859462456052082531814536807796354765398994801701492220367689293818784902969151257289966184326856161661366793443272981198255233799708866317894670581873572122218338336556245851611188683473366316743221334840204154079060337346824675514264767962128305971576286561700019506898947574194563592071600137037900057627301775858977715783361313615567449610538701326561352796353916387797291266909149925242304114982066476213498146120325317551317890422603860392110010652615547553860558489651794459761054266177791827726794945047777280971246273752595520246753591656917311053384744025437147478004045441441411402670071362874333879446636024231719239753835694869245666733083991250935368438877258194657596981679502509519891894963011635001451114047942208955107729209896187741850353885835387604470357801946439083342551947885836795618788813279369052202257246018776821140147092846316754522311184502521418455957052603312044231180784318775409042637341309123625373165866875971050504235232031305058319528443447615999403204804038007649185023011432289409501935757097053520505435560394808645624384241211331507743360605003344874339229447712862088532974910948018047322410022697545458809752812458165503011750909179391289822306167508774229887360383741369976613998710759160848476250023692830042329884652341076592874124514061566853068084530929487485402956707207874468899764034399541525677578776786644772021059548135777750280523078104614721245931193385207861066052919115887143231259710857221271086145684452552051636945969620803363787503886488416977760046348267441172776235280674134079915036842904680815464235295325678647616668323199304765285291076962793226803747933886481870800827174386738350273745227536013370478184146205455557576044797899226421756735055860409867236829775088015607309302972534659608966335143433293553505671924513607747529296219195598079704359707722234820611493990047802427780735500126655513937293519455707516427304913405282751326433611672264943202905561503196085567569785778517634671719185602196764705245928546410582111158462571063668452409754026861464431524422695313793335908592506501959517628942164464772655115352367524138610288849957879112360314746179909894146367779220857740530025556176105742015748446313337442898601121104705059353452286661919457381456547213142598473547490884711357392655186316868550758540905442306402989236688665045542857676166464826028052430284587065969411190944095076478906260233896841035140711360080206831058596424919741853724464683842069323823999382120285195698035603265674055786276456229)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [418950548597548635367961033494951659484735633863878967192496058494143802855849921190924,1027351073262290095348982514336276307704550064970561278432453108032589229189171421676752002215954016277568948378779,362233777308130038105880238570134936733,38803199170247925010986973952662101699304612,40891873370475058345429379814431910,126620295886277557718937750525746542768550259333113607475832556172001647903510898087014073166439487799352728747,28272963882778205114637059206242097507114417593229452390200580731978226866,11010178380629424810461967471664912011051232221959120067763,1393950781015517679604295926526328203156662,36348613544294089948449396315561143,36348613544294089912403002277797048,2967432401262328468134889683972356111703225,24309140885626566414948165253271219629915741370,11419370060543033645108856791828147157077499072,227086119329026944522070623072797380675558613749064014722675235781850811178177,38803245693227757678422256947869334532693187,30506011840789780194377462024150214,4437086614293694133112160033991,3005544026357473582090368649492814261755084,8378084639248548875963740348760816450827729725418680406795394503724797948389293128387623519362253,124843189705141616999562685918224250195514590713760955457903179711208900056068774640590037,127827311352621121874372002773020993824314903980454817695390831090354752588018078172945623,38313243082525767351178093281168873294503128,15421802053943063197645160975736827112774655466987256442958185214082081846840789146841,44948355254933632840597505428593882,40242836246230733957379544970730716,410815622592354598823865368713139574993774990609937647087798857352741368806564679490781,570911791224741243513593725497482463,1037276711494428457234355541068730904468913259685911548669859674190083139125715734748270411516238024900746596687074,15761153204293804737033906479450052077420699673329157767632590489729407839593674810989493822760202314816743,24309206231140994810961018652428933074285665512,1785870989814090243561679597899646721170668,14804800244202276201683725742471375847316786746759900928902391770633096575653535756447975471670433314610418,1048517509090578806119667,40242836246230734317731287372569844,35487470508304498970449370584720874760412405,3644650234838800511252675730679,32453885830527166577025303810972920,227087887038810016255220679799642606378702622789349511862931676783367631772929,36348465030176330114072247070661890,85374787894581265775454437133432702302462249396578504614255886,170880134158404274163000056371296169616690684919009590549780,36348583901434321127275546935303446,2398331100918685664905508501934271034678748077202711,290412569263999699819650853875019177445217559395320133131489103840795770854682,297649574841331962033624040438062171686046933436922668383955202841290341457179,308505083207330355354583820282626663047290994499326471262654351342032197360925,319360591573328748675543600127191154408535055561730274141353499842774053264670,333834602727993273103489973253277142890193803644935344646285697843763194469663,341071608305325535317463159816320137131023177686537879898751796844257765072160,2220494056119307375527525195838079426023426253494246663160692751044466561820294077779326115108,40891843652658051479112226904382758,4039055158716850521806505593805414313610045892117257339867210988367009190277913897,51643956629216251766903140503396367764921983579320354219902473359028623569280146730,2568167294664021557825611177100864089839646332195941783831791190526186586613722019992644135852545788432162330577835355732959482385483081817398,8377999049422057367815827875714749665823813797383203824635352088993562043499728231034029556735290,40973002991962194452993388687301948,1022704962087653487282205551234709647984894591121242900200728128404843928761388316709745696061,418950570833250922922056950637473920210004964759272896569468461989210209853651271392575,15456547098337300835122308327880587522468121144577161939253155925006212712248794540662158999212305332411712,51141424387913635413183118578765287026341553952074521476997047835886924756278156609,1392039959051224063813496778575749183960929201816238039102119690267030094651925621062896511617739731720775510398719105992860979273030,1022704962087653487282205551238002666213463023373114299662943283578511790149753968452146666824,68632568306570641020501455133854335580011545846201635233407690124270924797942023962401006522057465163,1037276986727704946058396581412026156543659933478814966808440520760826318068858699987334499349075007766828043836753,68632568212865493957147261957855040526346163261752192598636210230870433369857535646719485529926245715,13731926386379971935649667007890694231432241874805116214615,507522736813263704653900665704958680636708962799402033846103114562089091636585,1057567220369339733488598466803697165915841671674114442166868983586802160662990988068863824994902455060189665140074,68632568212865493957147261957855027039790409183153073152547982441784393077412532625559460811854945643,3465860874031296925161521027668120345138487357174492148186034321067303577155444216808185198,124842704037918560567294956052747544315784276179540993938625838078297463763118401526013297,6180430483515294609217078067871636115200224357504583511732335427868314419961202,8377999049422057367815827875714754603341822038667583850473089969426968820532334868732090899340662,165902412019195605606133097261048025337125942949143885487479,8377999049422057367815827875768677786681024297622757222831850541918734216333700956923092476730746,227086119652546304527878300608801561719794181832709747793162105555094134168958,671103149351027018041705017471595305567733751024333134645385896717905899598365521207063283872022928452465750100254080,2232716770757767333594609520634185157898547096909954378813043867776305542618654895308175154564,8238813752688776480724060537021066897238704764644396634253580116959458891641362533176914866380970510033984902,51141424387140639822342575434572594369766527101399997272113964541708722043212635529,4842033775193678308606765217045656870116714129200231892930624481356765973174298379358666861877639056293892995376067222931,3432042894029600795301622086996204416206772999301414750066649882720877125029983611659591060,8377999049422057367815827875714741436292256457535031875471666440690537157753872022148405358861719,126634628013156961043844198061540599804841398467120182146209699430793742988535357746660234267528041914569956768,8377999049422057367815827875782157760014648669350385405752324683803509094437428672438017116446113,68632568273978065399149677753559204565459888135177447330587526394630533879097949380684792007086939554,8377999049422057367815827875714726626751240632538109269653412785612864985021076390724259996081571,8377999049422057367815827875782157758005706361882361105057425553790256230271119654326055865523620,8377999049422057367815827875782157760014599617520090730375360357255552788544971243163644281855397,8377999049422057367815827875782157760014648669350019851833584530285007748050637539836953549184422,8377999049422057367815827875714754603342140812712438638750598484969111179654594828611903457172903,68632568306570641020501455133854268147230367105993268053079497876868225833459586515167384557263625640,8377999049422057367815827875714746372805928498986160080856239634886423296205700074514437275491753,8377999049422057367815827875782157758005706361883092034325618041705468616929894139231815195532714,8377999049422057367815827875782157758005706361883091855876091005249358072687477795835883831795115,8377999049422057367815827875714746372805928498986160080780016384696133080389904162449721196125612,8377999049422057367815827875782157761621782896983849341097670056413398463921230123208841780895149,68632568306570641020501455133854335580011545846204629850351865792912507665961633709304658598232694190,8377999049422057367815827875714749663815043063566704241174229795413564989830613719398137500638639,68632568212865493957147261958407436353582745756341689207869776895039705477211962968980038937464642992,8377999049422057367815827875782157761621733821208311839734748460982149982128503649642936493252017,68632568212865493957147261958407436353582745756341689207869760558162779784847041915941583745401855410,68632568212865493957147261958407436353582745756341687746278920246465739088596066326567970643445390771,68632568212865493957147261958407436353582745756341689207869776895039461979355577840182258120976866740,8377999049422057367815827875714741436292256550325771231051334862522436565150218469235491151650229,8377999049422057367815827875768677784672131041985027597513915738453437658059849368085504060399030,8377999056882088061419638397651268443052754098078442423244115537343319754534041822878544416578999,8377999049422057367815827875714741436292256532370858597887340434695317594747944850847949979229624,68632568212865493957147261957855040526346162722247905122296005338316719803805359768289520542529199545,8377999049422057367815827875714754600328715027183368981393431789404619044214175006585787775032762,68632568212865493957147261958076152545394054714906877723396485159551984490294649714972386605169483195,8377999049422057367815827875714754600328715119974108470804793326997704919175694091989073489141180,68632568306570641020501455133854335580011545846204629850351746008202033676117827180741305527183711677,1022704962087653487282205551242939179885465553981163878675237952109187012571214157309410385342,49968955306845488343610153459973348269379145372078468236986820978413655450617748927,68632568212865493957147261958407463346442919826700411958027377673633358743488194228863505222850420160,1022704962087653487282205551234707639214253571573199907677510225063631874709445659089000570305,8377999049422057367815827875782157761621660273394971689964519255288744476812750358024377361079746,52651934003032666580327539901083559045778939625208796932401204093916507857366392259,406687451196371611709915052690521628634345983104722710371793328555532999190224851541444,3354354472381991722199540864088481090796178961809990288370140775257747572170197484120939973,48990624326376615142345295221041662614429746856951450310149817618081297171004628422,48975801129702844336265524641663909801475968091570737917318953930803534166768065991,401331179660289808869619644233687219025356281033588243738755110085972255014576539672008,33087939860208439447674009438525906147062681271457915255823721608550199104934168862153,271056403334827536065813876663688349775577827872177508112488974761254260982580693021334986,2220494056119025761930930069203536641682174897927047757335624392083811413632979429791251930571,414883085585450893930804408292304130231431972740308218229522473376176185606700433251788,68632568212865493957147261958297008436717469373743590512487378351381792747693366149030505975296138701,33573607083264871715403874915231785873723282981220950136136674710984925176235470986702,1022704962087653487282205551234711254922938846091719846360838289982158741293039499589474950607,1022704962087653487282205551234710652492826728844831237693634962412202662068804294109936328144,33634315486146925748870108099820020839555858194941329496175793848789265935148133752273,271056585645387663811806684338669651045383452584864832519783478015473411037597340245532115,269067292699748517243185155346082367684981627981675441650021622107900773049547206743399893,278516434191534463444137418060871963646890294846825048281390437668870803492785340878527959,274537848300256170306894360075697396926086645640446266541866725853725527516685073874263513,272548373044056895992280023408128812295879196324569551264810366691933739473618293147934170,274537665989696042560901552400716095656281020927758942134572222599506377461668426650066395,49983778503519259149689924039351101082332924137459180629817684665691418454854311388,68632568212865493957147261958297008412034096735742731652482487839226521345041340141685370255864602077,68632568212865493957147261958407490306386975482228168708805904467055052437482648293142570623809199582,124841914717564110561824635173636061116989788891142389663015133266548634299132058399776223,8377999049422057367815827875714724980443042583844538074608687710961469469917876438545185869241824,68632568212865493957147261958076152550331170988637092971749938827773804544807733409947834363697798625,68632568212865493957147261957855202294254693656336446788691421551050274964026585521045204352547003874,1022704962087653487282205551234707639214253571573199907677509656918476067068241546526983298531,4098340708406356413863373938129862522430920124266065308655413271379060712653561316,3499679218535511450105466185385298005326195127851363189240004892068181575914299877008448997,68632568212865493957147261958076152558558693775243118797350850391895883764420843041087223867463802342,1022704962087653487282205551234707639214217648592723780172462129200662263417164778495480536551,8377999049422057367815827875714724980443165216415439457833614565041038121276668663377222875323880,10293784029025200799096164398984690163849046492459409875634233466334034178016336144458127395312593402536762858,8377999049422057367815827875741717841620689087475841212144664796185679949749993551862367806135787,8377999049422057367815827875741717840616598021073863888011505922605411026099875223473359257968108,68632568212865493957147261958076152550329162217996060999114286212515151904060550663771259366942023149,123753639871529959556062288715175288368965127932062424568941017764740843460153736194282624491055349975889321455,4157626258095862302628630124677603366257449211030701594259227229025344626318482928,8377999049422057367815827875768677784672130949187345172405839820219626622923384837672220970032625,8377999049422057367815827875741717841620934298735731918195424289093711991247521188653144540814834,220575058961234382062853133737754185577316179361324189734722816750256996489083909109296423652924915,3499679218535498785124418611682451100815082942777184609266218406211276741316150578584329716,3499679218535518687110612158500837568276043498604211704523268300292673392853602713815064053,406687451196372715989330539180727618195283947428795103036046320386279047537631462268406,68632568212865493957147261958297008428490951021593725163420464483507253557115056927307445893117091319,8377999049422057367815827875714724980442576705200114978243782748651611500513728793983547076615672,3499678854107162416828087020542104235822103873817693528662574815585793658238517927183752697,5979603578744324332779322140747193025017209227850113158476401180604590085742074,4287251065323056721839280650640608409438446005840807815191230242257517075423372463819245587231220026162012788047732645371,10147000117601836222353071861685356599638066333152639883715027780613271113946673116741646207913545358597266941,8377999049422057367815827875714724980443165183490365196644595251727142510329282170103681691786750,8377999049422057367815827875782157760014477002901543772640616046369892786014163234780949862522367]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 154641792965294138891164403820337371177664696197877308236547865183410962491066664385957307963401559553708888732145857716101137618181584814165885795437669606777576709946729955420602421618976043071710780805174122151340066451148163370566630130183674002755457395890251915677630245620644744067961863640063380991456888395696033241353429905285955987777085201269730112563867946668966517815924595795091279119674329663875609438007894293211722922899178379472759493121563856070202738831072018517276451758487449392378563922725433842433395618328839799405891434211497527448924120831300142702649055066362999059965282003889950932161313765787805183882362595626462999679046317465465189205599906499936340972018399336807379207046658520938424890055104948300903731954672765134355360947493932695886189759189255546706855082835671260946266197895046223605500357275751993886488561388652671623370488792653745666155880385064366712481130370335063048032498028885791072659402168537661159802631988639014942549685850785192630803720531330676209250823560287277825518263910730984952199292754962609038222168625690442715835441807995000744597611897304824240801076429617544376388348974152016563576859136325066311409424303015144656353614748576201804466486812088154573138150781997567151118756097295934199046253534367884571529285779636593681841656509282792013525580234293551411995297412155387820154178594514600452136910951464693592480767636302056252417353466430408941402114241435417600395116058573372214644642512797476956529368207722099787933118576513237626857385705592431574921969636988729702749987444146540311935872742833094499371329555620748204588953190582996371696828474814887746368861361732419633392224584680669622866642463098999980138863315713997400637140181133034240452420795825691558210313224998405424269471031802039043688226107780338916607854502924612664723760090948409019206398534757583305444099379160124275154014722810458407561893917822460685759090621361179622061236826292527846332304104124745908210684935393096594574380916338749782327080370850066055668989877180690625244426601273456474881209142212254498328619632200623544583647989728921343462018079952195953514480924851803442118112546619705059424036971043002456460436117817444528525797170072994826244905292384291381943723823323856059934095141066142612747178971255863622822104151138919367667580481789305820807555575789167415372729195426755288067152290362806278654257370839003122222971173622315001523223808825877685639111272561174173368658159984469040557459785325660355788678592523187029981019250269556813055007107046216001760713707980957945906032029391574096677373167757442721279602567368226218981904044608801041872231201119095085433957158445054107669817286666343312880979051037301842977861811267817660115300326051253920562876438163533637738205477712963084070434913887226765787980162735551814484382281147371662444496707173814459933111448596975455220265346220926260642602148915250161040630724421665223487129690974227585326260328097452548275141743774302024095183695405277122888079246283058846507474050421732923650446844054156006715441019816421764425623878122113061286049142685728444967954943996588833955533625732399205378855143421605284278794522020024268071312197618778403037258184901610801013895705786720951915465434849963391747962636909609711636420081859761453470583764850307466601218445679341768233966789051413240589696901589665891203515618305397500479235289226802918496595389203007889596905492572876103832833619881763125481955663305898679197657346577190505728199031546193110668022841422590687224289337023685867376377752419591824)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2220494057455055321242516042654427951201835055960648329886698105451939702082969105948536315393,3499679218535511450105034826238623595089480455609970875149226697757420926754602219244461570,3399113563658872521097804681908185172394780953346075655332446786169962672949672894529641987,1022704962087653487282205551238002666213492956388639090275325496466186509401351489576109186565,68632568212865493957147261957855269685892834042190447999015246779792276303384248025729767927183416838,68632568273978065399149677753559204565459887988054880790518096546837826694864473802294248917365267975,10000764948835826890095345662855226071698085915071056595528393462599467067166136846122350956631573160576261641,8377999060860673952697931534894326428227320818882091629666453419832990921165144013067671295860234,68632568212865493957147261958407436370040001776703746004651977910078453982109613959984297598875966987,8377999049422057367815827875714754602337485766997140667489948189340048606912843200788765218020876,8377999049422057367815827875714726626751289705321952919318301692225352413279024556641699019988493,8377999049422057367815827875741717841620934298735732275007347465583682255819013551026928636501518,8377999049422057367815827875782161053032264200640289108687057171227825227987937577130480329924111,5979603578744324332779322140747193025017209227850113158476401180604590085742096,3499679218535518688657061659275265417537938151010744739593768541514023170942186901320343057,1022704962087653487282205551242939179444055952378173306841808206550379065604964346037511757331,2532110859325385000567869850488541409626421514354395846258786666191359256771862807870283532286828386281356812521476038164,8377999049422057367815827875768677788287839727259181054280925697985635723761110087936810732854805,121262421062626995576541978039935751757868555212173932283062405774212545859924549930295246464639452333784276503,8377999049422057367815827875741717841620934298735732587217780245012406237319069368103989720227352,4157626258095862305920242282454310731251794356414873277443615554391112235029208601,28115295388072666818513137432822787114167045278840429336237228691355115516624919739328459021850,8377999049422057367815827875782157758005706269084678679960243988696785137257923569447013982510619,10000764948562420549495480122337431618352439840219593659591454105887727277122056964428986776203159910477831708,126620036075888166212948192009329817509460021757858334294430942151485385470286252157803655610489606246951394845,15456547098337300835122308327880587522468121144577161939253155925006212712248794540662158999212305332411934,68632568212865493957147261958297008441655991939055646608719693098722479713220876025652772790482345503,562237999567426691239947920456534717125377768518126016332621196739832551320614657149546975647133872528928,15106645492130122023084017268927301472386804126023375350765387150245552366796054369007365686898348565569057,8377999049422057367815827875782161053032705571333795153423679241309943563559117261587864363310627,279013575117384122229831581543292328152113348402220657987829839373237756366273985388846628,68632568212865493957147261958407436383202632066306167290644208913303071738029862661580769187527237157,68632568212865493957147261958407436383205645173317653332524085255806738271174073948126996988180930086,68632568212865493957147261957855269685892834140285127660447583495158974184498531550307572660291345960,1027351073266770131312238745602833469657997472736702109946588824882167187226172891592219892621289923929352846810665,68632568212865493957147261957855161857625702045013173620040858100150287326053232039359979920535166506,1923968897008521085152571903231151576950828342040696934468685492971977850224946497885126720635164270123,68632568212865493957147261957855040526346163261773145782235192269892647964339685243304220909415538220,1807224289351013024570147790030398731218939503907291491603575401722132698292416800009728380544655400493,8377999049422057367815827875782157760014501534810857477288388040141949408751453088090995600498222,2945654329941647685725169444878920879808047,1831557453664240942858001161983511997136862886242282872280156657291830182957703766916845355372057304625,68024304451106200601793884259821848212352563436262923773528121363497405840694111143075544045202910885432764117067550006841,28392332280064384410923180258657242469951705166887406247550279990364707308183244257594133552699,15762970536239758814602532034057550072033133469693069901423423201154713834142786805081409262385322059210302,3432042893999958020015103454879839860369135185675073965774027649819026162848594092928114244,3432042894059249000329918826398243220156364115448871408173028152931548602382506063332220485,3432043258383780466771902840490655960835818419101531585577323596899951235160897680171966026,3432042894059249000330350185544917630393078787690263722263806347242309251542203721096207947,20458398077111342829034119327839690879518861983761243724,2967419107278430314271948121839390065532493,81324158847244926374808227875026534623828816870437284393787488596107904825276563070829346123784536043303559339599,68632568212865493957147261958076152550331170988637092971080916471817885850561661861768383518518386256,1037271408925631842938732322879283035059252802644719281340388663672488646099247739767373265135161090573705976847956,780530556389915607696770467434027843676390176095551558438560202868319331946735122376731086634779251910353831761509500873380610408413571139608162,5497978674100129433274693210231314124993068333046812472183180781127599200428253162083579131260785575321554889542683696745,1886785534464995083319197549495213845012758223489440868336977003056613845251267227158218599357122453101,13437687242533721318403664177738853269229781949537259986544,28115298372679988882013631885535623440664789930002886252045572471798750479460220687133872070258,1037275812442974543876034615655401866846876822615739962541398845558564819360770537879512224962935996488628635278980,15456594671841869670376698592973818761557131861142574372688201938852035073546378841106438255303811791953549,3432042894118541787688351538462567029815157273480104482420719662771614137391112410460429966,8497326630348435670632740852862271858103054608734482846505187828577602360680731344460202658784709591470382239113649862,409480037728948084952309654863951218272332778719194455186040870111589858063473447116487,4671454717539380773136313547505485519712012701005525537130912607165134599424423291153181621340438267426898356461395853034362347218,126620047274611176064159277733726446932495138390830885861715644451909652126228590683287314259395718619974442715,8581055893111983778445797093465762394356705915256027327746509843579997428166190537490328251735116506467794299822120674,11010193347502317306906027066050362650326565763450309549795,127827311411906668030183765273120678982168111315492018189231006127319119356857197963353931,8497326629944645514220899378844581224326254095723330575660063019718354113069650471925550420657497907567067327226814289,232589986038287437094282692678920130314447215713978475653066941160053088816995207642655456376233810,1905377165625658144707057422236235563155138745897706992079624645610642176995048956409064613928969019228,32453915548345944024502370166153053,8497326630183272407292178118024425199511330032574545107854626857862697484181223740365898274702771843485170450940665755,38268691076667605012877859388421000790533261002308960454988028436924833636344374724654447724402244329671885046507875920197476002406304,51141424387029281757696793001802808856800289099929669534189328567523070616610643873,570310089972502638712319760519075096653667542043330004349666803623443087244924018993380346110489323786937359488136997758935039]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 552362952855732431851803664625884338931148176068790096364331232076892715172409554363928221950019246311607325601649424175470057003222782400908402737671490320288515438515620922966984086749109092195911801474860902957655607376622119370777630119076722615326993676606297393624253661082766785999114586351509427361995141676510120172918439828504497498350718819663472300042942956551875455573210842939847965921487365053052754654235143031575488454697678754959310089436703016051578065268729757744632681236212060153797235945915749463761887992905773357767082617671182301762847389013587600811861916467059141025909467295545108881203204126705041656229181096498948903085901739396497874478930483952640330294924152780427230679187831347286583962330154039816161054397811313086212362559254400657288709563064757238263019130884360343504903312884487470785586322765835928933489569136285588917500700583420586327168831081349209500591314094208465819724818825139403555681885888660912623014312801295676417684084131090904638347339451345598125062371616532540842857451534147369882914338072021372371025883462981900556495351294041389335789502898405900117242089415210745791192026640948085787327806612520977022789168394446553049969559776884516210902323394290482621624238227328781073442828072993024083517522449421366588288167956078953788409127440055122122634311421855387620977997810817643792374261164288656630790297010882038069379345527486864060876154726451527189463352031585041090189178535791442405715182404259816966567303380726427982096634400447768870737579666054375605146549141904061148053418387880568279510680188960540916716999519706191143252486177581525129587344863624616504624500199062724848112371001586328319808232619269798512062832234567261363705772011596169299839420289503876724971000800401713894004860293368207501156953795517356399469209489135823747400646507376232056881733872566293635338930176951704710368231183135828451880413794641528734895576090241566032697794757161138221442213484911854203559790996468065853920410043582128016044616223702908276873403988518029230672741547719098662373593456711161941424215048584434635906141251857946349629093798561072128255477638166441790755584122863412787126967843831401737210634595520183223283566904009868683550462635229602888677780122239189121128039808994373141833476585684556471783895268946625955290006734546197688861365020582917700808522019464438253419807649674397989610480109146332658330603143254539579169400169471550793687351034751669475447982377618933192626399740819790809715517784823606422243012506218955711499872955337052255083751692245267638539707862062868763227958346945670397160361614584781791257257541878346709641640462772816901500090009124367892938452774598681623005834556560998797312391675778438822438824420817193224656559685933012494976887611541489571746837530784606398252745463617185387851906061862054112481954032118844929361749831502532887215602102158901872232343557692267067611384282053278658963237413727380101575819173818647206061177567550064377871843895618014426704000355690928663428924568340977420531796621701007002347560954193062312187372906397546505688303985123654)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [127867697076678034342017726502802407657454996058066151106112783849654000063766129398719905428270204047870500871,1037271317161043995030783461672903466737222904218725256070731567807208670212773563465864402520915933782733213507615,1676260544810931056515026775153643837512777406735622178,56639165759566057530490108493531797490523776852007,69618206718889649702908228147790890123076904040526838243128906600964992101451505684542664593157871092506373194605482057769,21156323123231199583857434219205127961129760507168791150013570744548727560398569062570893340729795407220664365697443718864967,109478932124239123687034596447478268451062132796759971270664358,24264604741408547612135159996686886344465260715,570245937199629337298659337685250068103507048584141170208560402425693620481042044730483158371653565156567689009775334349971658,8497326629944699273563606151785452267936711762990589097814965769856419280884592120696147127319048672082996402027864498,8497326630348404307643463266860404303973080291097149976951549244397735002216618715860411638254346302855756176284557748,127867697076678034342017726502802407657454996038318288539383762759302299001804730369045207278533131642085679563,38483127561229859295023768191310296087368692095427703314523601338794786293345177317477150814158369764872730812885,21040778411705172827901118201775340317836966635325597564292219526551262668201520846175142968626739927809454753806137403173974590750236092477317631]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1048402654167501062347839648699648975932126228860683674749101266749313006210812102380867670647398153906934134476990450930715225227624053190328731181171208485206413031103818752486257861045559944881987360333310612942793625300352421161354436253601250013344625327033038594174810543565463226782105594070848955194242008767895195555314103655970231198967511122094058786143791967433010331141015156836660924555321055867923420966772976973419536817614829108636921395322529663249219750646173707023752040611218709221357885218202500052830018387156084441530243101521087421111707877746712570841511528000825379724262477045351882958181974980708372398027640034453309947573130537111785445172619725755559593690752751781081331337018281138232118232891692037467839155249520951654322209421403937380009833951687656158713274374869315745813041458334868244956534235668572015131007006201056298771043578025646773793929217177972029840592286034477409709441334084989260818685300179406998518118705498977903408023469961028370859055627728030354756934431675751415059901785415107269717924318307238593179194921912518163662202147730898441456443501648978821181038366577599824680461446633525039005523109177697259958634531240147979536883382382303626685757106722150403053723811311840136637664248196843046775758039421287504840857041929339843581001417453094118096188512264063190600363931861128902131790339907531243347782911234102441670259199771646775676831968137288783093370688916508980503067069806831014983684061874082784541779848418199440151124867618725739885093345279486377654465712897052545437734075401438895095708107451565212762632594151611781399130446490612617976438069734303690586494642996575874804265811658986651520853947112800908287935250889672729071809565563004797130881544329459878572427103884995084539041043110228682668380720587399691393548536863713370371768708902086111282996659854053005438231709789451018121861410727823977404710782351521602154219232280235220620875668487818857483407860152727508481989600398500143068175874210905417590344674516487043120008211201475036475417185804265526063181260328502782897753500685005910576856559326236231943527963591164828051702756727431397157972867991095199729247131791700282699868216169961683445910528491884820070603229502218209137541389284725401143512343641319738051978235010616420915779133233658141948542243331704388139137749150746227772279342393018637886037728052937488385105230921557472753725899646263164995289995725605663381924813388998556428667156126250867928776537323857261668897979868239731733273127618528450651417045329285045179057349270786872575059904388651065661842128525505843242928895225164196563607868595948042769305743280085043407463729459756531186711266322631258873253388057977690310495169178771164225678146551935956134970611306412096347731595435818361006788187346449305404684857097658250039592951497540008001)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1037271317131921298042432391575372591300868135130687145729365938703176181748607436608416397377813558603881396675163,8497326629944699273563606159936082789456705041275148762693212542860548387325845994313728449470813091738526186561708670,1037271317181201697710383699567920447262338902721820065545843413621308572121447690306485851029343831222177677550236,1359072559261250401125442332767129981334183976786279949439967902,129130254632876137641092704363473165500021446490571108684560588249701289690072464523023240749217067868253954720,427195464102519208750174383555823022406856004014794089637325379967653048210523984863905,232589986038287437094282692678920130314447215737923718479096433968787196811608151945993031809868454,8377999049422057367815827875714741436493221891564186929880493807892878956582430988785924190610089,68632568212865493957147261958407463346440308380727017169017214070985134931186367386881844427391869613,1047492174452146457329809215510957323529871327545901773406556368409208620388698410118932018989353259857246886666927,1905377165625650684676363818425713626634716615443252318827280144149538686962824103144022981494320505525,1037271317131912547871309412941805756289028589015619229194302895823557625181797486309638977553823192426949277491898,28392332280064384410923180258657242469951705166887406247570883105429011918819934962817484038843,24487546844556111999766572959256573417166906044,1037271317131921297374842730242387036491819792283447936419921466225484061365253357857311964859597113937814318326462,124841914717558682807641635976975581227067506645461763644799944010361666013460506630791871,36456596684029751414326511339451071806415552,232589986038287437094282692678920130314045481226858970910210964048816970465588237888252556951528129,204986131681861242164076110350304443871907773326023,69610099754611766079542858501258341172574388230525179243616493728788407603717967392417966349696390875016080273929672958669,562237998799794126496950369963274160589922103150413158062537835562421209030443932153116994897380036944590,8098360459166099673911304912,1344011896296258296781063657258440197182714910965080785,291121621620745518254949870534413460178,15456594671841869670376698592971104884465632262812334427727060816011724058280777890386763468178626327978707,28115296383386880189510473764758748652048393853933018538037083880935440454087935356051921150676,63885055898857827974775157803207843865744470595339582950159280363874049654136619146288507558543254334888166400805,232589986038287437094282692678920122086321410472629915192280817376966743833408001423036300738536231,570245937199631441996538697282582100210087915326382355325471066758185454906801191333250521911467740237094694732521908379689808,8377999049422057367815827875741717840013751043208081436156878400304073278542636777804043921761154,68944645430779277393536528904354565553415848638714542750073560021278233050481312071122982192015438885901800610880238494648,172365916608053891484942334238973129958113878314209246286195236590487913134906542842721918887954762727752720821935802631821719642624192495336483300299,8497326629944699270282463045856111089761243304605269346041466220501502233853954343580166591596237130828364098991924175,1886785534517992338196241908159832809987461164071785282534109983304788909597900164357783541900518728658,38268557044264541969037805848696460181561082083224890114728860973043270338457380284609197875082900875285985631215961600212554056049624,1047614188632289323474281221919047655407298123462499897104042589263780219555858004811428591200533848148510561641448,1412026103194161802700205675406108784040663714199586288078907082158873705665944790726409758934073421045292210807111888138490344016236047287527956147184639]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1165651907486476718250960608978226942982106646521542483126364761074567977572325179755716212411875443199121890916941920473683226717526292769873815598815483101572838469880743139885862750730674665492655721491019032266916253951881204411969289766104688608792469882197237401502816351633508474139928879068997764963304621441311553096982328208766172104212874155498180728771159809262375787992834688700777012922676929302151089554198064603461819338045594764962822915984553971201512659226813224030394660957272990307784228930483117400851388100437202272451451381974429690358217177010343808069429654770878693493444251107047207103301422120135761668920588556066707446732829453433678309016396130348729118895621158002248756173931939869606177438667630838317046579090203199601170759726133604953896758009834762011506018084073847618295423521959805212158287960394715291670195685754635059661310430254359928473208211518301754247867698720689605661433904299914225138745439255800004316496158577282503863012943201626978234900885676704611151942318438434140059410669167571218407374718720381500411959072172272705193534208616397822921612389185912486235923454143258836182697853639606578199067543980405973387525154166369952541638282010762924808472507613103212980492553420868224929176723889086665104676315722503954313436736535902445624335502266650964346105830568936528311631566872617383558681203304182772861995364911484217242191780537521211801197766295158702512994921615019963699592739388053678558553496493828965098241573179509112531526573033407943620214887838945325914194568086378994511879858124559468951732723700922100366715511696954283202060891665633838758678966940342960107716417468623355540584937944640438894445829916194521892120944049158797843104929698638163231378579325117276452931666540169363334748414071384553633964773790011792816391784443174999379775397507970083877856760713088626125274316135710571618733551593727025063563825820212973007784827372230597099223672398842627802965461856423602224609026385875366633569698805199864465684629432977679182109707795183644085256407499800389676553986896643433625841751317621179699269556342504464425890713254071704887420869773538530082053807144540594087934758574582976036463281623113666176660755194344977737369107841251713945372021836564827686293991634651729538387242872495630299535954966676854250243113844430276891117921593044870797910593755519349461668591816872876922432186644458687065153504850311223674065670232345840992415405703110184000948497250916897263219695413090614279753462636874711047013823448844585320926483751439293212161213923432298519643098117593021307509485897946182067709566651602698448102514830078647221245866942841989409442705809624977254130602949308543312478348817760055440976188497480643399472840044749986413134069535713618344610287204932557473314560087121727771464885545907128640621404514599469759954995941494500950731376804685728332352378920918037095611755530731939358013814641)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8377999049422057367815827875782157761621415047163457051457239945440007623006243689763123935421473,6277859095411388713211790814114715858101360429574834201642,1022704964151939279432318224341592315872761567576800719767890402821633074393793868347920720984,1831557453664235968168613160150795240514700590221980940464649697210720487045506672997389068959725233561,4605853690815921411050394421100551208561690352604938397416933168945577638751044346531502704589023505811613086,126620033829580236528552517371086767481322413259530307907475850066791285402554640117939872335980428550364833183,5979603578744324332779322140747193025017209227850113158476401180604590085744033,6059210640094979217133027192940665961666332342307741046253528269610030362371490,1272184572344690469675378224019603090964788792313423268,570248902760846950713908828051424029188057416414919945776479658527303094885272825554694584671177557444256231532721842340079013,8497326630348408793148287613191344049337138118721839504633670993969095787493564275875402179642466272875071844502316478,68632568212865493957147261957855269702348884319535970414566113730998142671210481420530926526054639041,93546855011643839560087468471429487092376485864901,28115298372679929583798961763429010399826191084281232591547540655538416132991770183970836293063,4605853692456359454637653364379927878899771562075532262867459298335801200418049451866926207663160195423512014,8497326629981444529084651294838872875786880787136040244120498397329855413675191341042702943336497820550590728000087532,313531775671237861019569737824390357926884575983467946083812768631411853412110898548212191916000588800486724754907653622247476982263686639,94759393971556819351125920343066186457447239178498507630273933333131299142568175036569209933136588110196092792411691413126576718836347310024802274434033544963583]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 470246326721233035230741398293081131273545222814309045646303695920425283988110436493939543600707250972466845003976537767102088398948837468604999776854383680310680520177091926722799754222276170737897499617956296725724486715581071900161079225537527680749027811777887191661358954587129007069670160662170365906972079081584590837327017689846605212228744063544988907390974556944771834725796467319584128150054815144529495031580416218156773617796334065198327837158528398222287065349282974569578243221170921210212567471553605093363255883357690599080680434653434089091580520348763163474818691856222383703574776934981549468940032786845071251321687224259066498652638476213265185493123491444316113203715807624482062614753626996944531490537102090638004157520280060199226678378037605837144662113196286741725705498207658391098399539414654161182851037812974484107976840250799208875880352671060479902325944475620840801900315278970847689727440343233861221806284902211700657712424626594245726785967315788352769549087090717176083699818744996268493740077376626681264949656164602197506914477167542652189825026438815903877501856402271134166607897165629170520934403207422945747329031768815690491565664055410969953368292606885069473726262951366285118065183437562319959866078890484277749467107176993095279322083376164705748283816051615419749395376370347883218527583089381967256119171489091286117170844783414211965503417494301188075351470732245072636733347680507309024651427444603077517698619251137138628722106008459247110481682839641310863232968733705828796459740763217246594233907010772113851943319537157358879070329175992940478289382778283508041105435522648962735934076714488879293581952577548662006424790437871729458564267856782363738487563365739480569215500557762037938915784043560579243510612449026016354725393142301008455261262825167376161653678352965029344603271473276843806893183485732701729538092443759054212034896470836156673590928572378121833278510567956709531179320291118648016653818951475823058667285421410215731494591110356902165484034906380941830920717069229442442435538310231746454129428774298543503206904257316554456995565279088648599336133920007957403276240813442133781611878260720674522364459530192629415414561890849498454677590835011872381044233654246102675629382415398544995930643555475958830919903034214414120523646274507409984544669381701994361234840759136321562557704406276524870119592923241875738462934790032742741880137059713543754178100492256143011330964614901260859990464233305082300092844110025728026837120670717538100014972871462502396394367074903517156973023906394784312854477744505466152886780635663691768609982050373464527707912962788710808397032479152015943223465209505257871914272117200973339231893221475799216313882049568489734633490951005327647508948406141456690177358736539671027020751653855860)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126620033829580236528552517371086767481322413259532316678179730993177434641163342679173080636679833907663840872,1037271427273614754718122972465509739101257560671999445205683577083052209980559593805602080310078295058853014906487,1037271317178961952968157002514434437759379069602515028636485689074087952105370165944790810113045113293005238937246,126620033829580236528552517371086767481322413259530307907487822688204300159260564704089484126477449949756893031,126620033829580470249916277581221917898653063259509330566635140769246935137701093024131142972440679058948335610,2967419107278430314271948193896984103462907,69610105913129570322517276184380868634888649209545105305424876475632813951868701160365811501218597793676864031114276218879]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 499564438751656331289462378872043569518279299363723821194589380386348678371241202503145096494036916303054954790506711879289422741912597312571105387726010956510412136387709291768927487892119100866904775333909290556501080016087815465739604815405948691389795776808359286394128891984419307734900596505037649330983761574218579941274410586771591979114757138915397310569982143779309434071855107626865079424798168521957192937456278155707034923229433400956241696934046276887121258902102066749184148180306514552838198272051407376201227278322771302118141822120628194077675933599245726020865206471665901529852933943518525528872771131318947749694276601807683224490867546293511411433961789487424489376027923460552890382167122903197169143860283734537223700565400119210836536427216490330727281238620536942256057485592269146178388917645033672319947927197401376441962142985209673913368721155009358269691904063875378700129522690354253618408662826921168387120141411904443203422004205109319324791083825224010297420014739813089827099266249849122881037302095099422661557473607881361710768527365546822740768802913802144042356199425489163990508668829669881231497718620890901587541922118241502149414467698821621121826064681395876782180944003553043755404573561460729753722945319207960133081613093309197056935278912230261097784903283247220315933292805947297590907070775842836517073251641905044515365139966712740645784674436520411977938226037989128620603269810719691675281761764970096199691318981505399577004704523022743596588655594710529238898052474865122986956596340198384316572688299452452922309844173934380567337266709072112261277407393341162037195955275425809269255359040918535473802033833847071189745841421500762257621539593858913818172379824778893418990020825836974635551337124736095159004727103486652311402472422637582858653509300387121129695660259589910550647788085539244382518105967648990356567459520909547206006972737755082669225742623701565184606617772670823241755317506093462681518031876922409351976521112291397481090006397685845878024715267990696951158046403528234871175033178854687668207204416877334178990812331510632575706300176863636787548747052489117720344438315865317035554362683235565938119288430325400130776182110747698701795574310564970147997409305310762210339519509923656178699107342206933143693116303336530101552215228520727669186733187223217956275822420607041774519977568280242146796692916884844333755644721676092554701410238560186812103370284503124751451250144795604013703750257063800367243107313429480247050113357580223299823589763762309606617369350613135400991556263680714609766266235485146715030808903097623196574399636863238565992556828450816373410610209675451454243455300220888619560294350940374342167194447569673143737140165106073763891732897388301280)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15456547098337431216864320968150240171059864899845008289485701665374367658064140834699134966567505768851502,1392039959051224063813496778575749183960929201816238039102119690267030094651557807153791525383744027024354589631005224877401487550853,126620047274611643449857747563543802086414252873886422013532181398452877615852685549142776211829138078480574854,562237999567426691239947920456534717071454580759942218378843618229872058311924398732278203879153775782284,68632568212865493957147261958407436370038796573170551761945321438509198110157722307738960504249493907,4605853692456359454637653364379932402249355925585446652866688507497082200281009201185963922190538086415444374,1057713031819425396382369405933868178326004064806253733014720201913813822430804962949204645562175782827382970362265,8497327532225452070650863390437455782717501937025019484744845584959532464188970821171988880012298720067889166754621855,95693117077117442361601640454752568205105287325301786320164849205821569627353967465953016261407178509810136213315181114797044344785072244771574818985137112459691,8497327532225452070650863390437455782717501937025019484745850019382758366299652644296497068081527696271924928683551152,8581055893112037532319609360766815773008494837382591697322549281912949490595134915750854539163527502719267424293726648,69618121759216069480109513928349331165338929182390381891992474671093329123791233874841216690641308809689745831066282863054,70296009876373811464762239883401754812485589707838191211429561594661565534132817270208204426885771538030567738448883591635,1412024984562515107133208637077867585353367335095432752014559513978388224816129173990756340884174211472168999406003926827890751862174142834522706933819872,3530042015877853066319493346886399764044206757035011566613101664197334092368774596288856534400094341272107729133452874727133537879968725372957471005710558687187093433850721336404479]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 16086801488803076444075774475821655798224972702303687137274984749636503746689198533550033965675639400397672433074197299405823366813318162957333119924554509535964092119108195840032110698077041539687306391442062358412135006739550557886711244448010369649231010803695452852393778089999348553824178610154426130642846704251918769330669872813914513376989762449413361573851883043032180443599054190852116832080453319478408153215605775436868597004873117044163646424169260148600403145296548182981006536922417606132832085572058292325400051710984754198954612684277656639127712735251824919245935305983239816842957526101112492247640742869559641497502171084693785512082742708713345801512963256904552882980105489100536163109583713257061923173206100964294092375301424675472756695082600757667172808473095079503682668071481698825841712635286257245133772170447933929783871103399128899208585549027837248177568440163252938120231650352058556242680847468033313073037422384432509850029830846234980644157253208054393343987523065322335510932310156868270119387067861231665721404333858993351825398123504567293719145491081776431091700812955935041317016911782339290002388411115747814174394950216154563789502036091827549187988397194960075718856211031360311419835822971521655230635468060907199538053343410629571152447177392905589927087515932588209150070269969150691355239503212471491881938425479403015986566778897973898529269150098557840382561972122809579113016356952759586572527361149630094342563040452151302237235656246062485699690780172775357139202700335732541523692324083335694892026750503716050952525145100181944128670485434869734626016837867916243337727135818960366192403137252346016077096677177403367808306699089117360862030123174653302760087143906208080569012738501011366358834288046724318334442800991116142511912432732581008453657044715083351793301705421000718405548881875657975864670703235963403827471179565763735537222622011712741212411962253384713218263323681914226607231499774350005002239132936457344987202705479252331143662645976196931454889321568887472747131381968358470306714384875974050536890880286656171488389611708908953205883654431086494854807434743881573047862324474226070532075866943185121698883771224843294700497924097897471940707256570756366620860201278002748876282546725225738605750926327330013927564252521008425939924776523428699022148481452105573299224772840598059446577717863107525658534445016931541444052063456824816996458318596874097024970525664865224015398186297876232799683684222111916830349762809468152663064418556837110396028629169283978149334758730484749638896578419367782568573367591962978087246267799608087695591283727071205565074637138629534048392104027437198708054154719270607534190964193485739050914639859847977019498025318780437597741630612445500196137095572880943401058581422397782017078717697207733879457712764)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126620047274611877073439801413084064041913365168648956684339314157349590573528541104425283469389296839958833825,126620047274611176113058089026908972939898553407370951735572101085548688499901509099262266593157855082948176552,126620047274611176113052120662293669323883979574218682276084416280453446408461930639128005581288109507331861194,38272952821785664016326932065355655092883273849169655204537721786004208207246217562674298651792928886428848778325733647873189297105635,38268766214933292021030928406542316356215991455945875774682409820554115482633510200509638281782780214262831764285838229742845144705818,69610099752506976446793316853252694840332769454022998502555373047256046755900027748363497491898800445173854954972675943272,15456547098337431205424793734990108702978696078829596015394743167147559780510944258516818237077210529901436,93547211823567016050057723370925050792959122975616,4671454717367886000183890166075106970658536521454526252774820779773903373524204868257658847527414836601184881494044381799075916732,1831557453664240942858001161983511997136861881415594663981986175468694037354986223633339190800424217533,5013511306160790758055181556078521414417180549673385051874324843674630277077278690338881795860837551823314119500798995400,15456594671841869670376698592960249376099633869491374647882496324650479997218374087508064319677884472077257,4671454717458674382631854873332189846615895149645514902435482145802114130654474968093141455589356923217458381984532001351924820942,570245937198398024605022009389413670130129325175365610824385506904709168736177281612214865315368097460988588708606147859426291,21038435037367635646842624914162705875975746172424072452540300849858341869805686054770445224574529626215885910783473073563995142088936797319048190,1037275812454173814299508962138948316707352577062371307158146410316985338118601408479092064533246496324271678270463]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 328616033302030176669022762213312196829617942248231272306105504970224880070383826430538794706381207420629820919808841922123300710974190394313707753790455998466037652759149447633898444628144120125112213291020602984785483930836407762889300681378415464192381815270853467427557198584356196154472280571212333673934429341398302013557324511928674524393009752294312645112970747902839504222904755092242168689251604297444442860195608663486912878961947583419439490058015948981814405959793673700487253484549661464986004594832033305579490365879265566006840245319379291855872623409571213475436910062792960489925871409111723237520055526848932651663012152405613350455692793083019192129705386073534679265878625462690062157898480843884622247623542680135218333165631042351316234993107035179426037706757160990407820838948073603897845950548162291065154704790948310544772118748756513479685295976237099053005264601981550632834836981279123282841125227791489199141275874311713503596912191880715283675495885376412156292889539676444796944825730888933687834610658497692797519624681846408599598513473342644137595418443664563716420061264560460904295171537857811478592089162432958042751465862443669765298719561584904422539226339956587528910515151996005591428026266195382328310635534973447623946807295262691916451341309683669431339667047290895538956575130418297921191700619718710165468022843003988434664156615244425636026253837807632945429779677928104126308003190249601728040645647165042781443513398990314741155121275415231186872882058256966744797183407112638334060039200737566453715413700155319922356567418386844329472500249783583975583652025527314801364242593061604767832771981809268730109983979730685719506160184785770660758614365326891221573552664961892540931629213610607988970629794935756524880216894469299908569730559958950625354893125171176609428643389776263110044604607641134778816737054461974874714923026799915660852424591041192178769717391868496383748455038646925105018301834427967993324209757909107771824929699393857693046153071012256146156895302843170587090120079024086954751766593896158811633631189894061522988032001684719287392788844101090950011981950491205588262000606625974210010681581649101321023978943852453860472209474920382265028257780097147710767933738130564453005860571345235267871032812291132650816336497655162513457361490795899512714184804342545073676700629697759033560784652759442645084780448110136056974189914083119584120778875959351683915746194859233494942559023285853284128686059128733252490453464508966134310408742606373103504659370160216883736754032128786333786191135309423271203886899013000690701577181103538129128650828913576603074684921341414999384707192806895426396184499634996985369125885596558569580437024892854710252889798287605518959888002882286474816884647422455883551756769671136061959528337656414663105773)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2967432401262328450003216431404924345887821,3432042894118534550019424718455111564480812324269745640321836121719750885394557585707871434,68632568212865493957147261958076152545392648595078293799063138004063303013550407635325763527553166582,2582558973801263000625683714870849643931259742299771733929683487298711696472467048129783816350082594368242710510724820217,232589986038287437094282692678920120438808107024340821957007394407730803227960651376945987454086410,126620033829580236577445360299735510217742943013202316761957296590142916535381793483092656758516957117621054759,15456616271109659046399476785366938301830667018792666477492669449575959672495229668468795589834314833046825,570248408495921352484979306934784930266763309511294521364599096116539006544604488903757499618651093833782608069546338953571631,570311421445097229966952500011851055544474693144814283054715738431753628412290988305473673279747101019328977140147257094548795,69610314004523691366118414045988911007333665036288277375369159071104588602618636282624237162768244629364991007071903264214,1037271317131926493163401320961490476387266053399504575661264787484231889349188199880914016233920474901847459606009,4671454717529276617564321952928601918908724763600132864826647114519503626184273594549296482749979927125810689846730686880007958015]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16461496654158195024970005501908580501994480035707745540853309604156763339564001625392382933655810841891538126017799498505817800236700616288318957141272496479905347744664063303273498854620622068137507617433675508245576408989382858578668225574740962536405206222469560572114516436395243558969538189954142357856816822971536087026450439211965395854667467913102260384564550477043895668031489149758460208753976673658366976431781412273269996515118661508919461792294223810182537013741098104433267905280458090259323589326721400363071379606563326988990898971274974090812430883856376733549104269045249336215175873563117962532103817636237401990705814952107531485678551006403321297978902170065940974824194324941510782374290626759729798856217098198446949720306462988291162408213246237816352053575890197161443325273457974728809209386338033011555762665366325565532476457959382175003426868433992300646983234116558417948018655717823339505160266812775245921951340943892922944438347063011944965117394565293951866418889400379956145526712891822368579471110574982810509794444132752077072665726149035771339597492742865541555137027284286163611115769684596633914994164737913263035877109351444212334336017037287298526779096249902548050598821818317254526772743570500737823839467835092495412149366710180149979619436294940432398890646173479290624768779040709145119976193232846533645555125288611123988969841866035316823024038809265233644867124545798485929925623519961061371228709642280583827027280564125834797408945068676087593315899340321171981493362468822986022450593042516854716102417810393468166943616148816249284013649451318365077675324872712136802896408951891391483333979097907650573319002911648387737279943747282908804769690677922048612516158330294753222802199948673326084082444542555388630273158346127682617156716703942223961907048251789634222601267179691735069019412826780106163473636252828708397212130101409423974871000025270066468886677180355039458069546796489367558006984247241907649862632572752603370606770844274637293683527166467812948375536773866673859654539673782767672994588552860920156391948404926623108861921621719042324148452090689504581893680658981286484940101393738950383923968257694475829446413084974963266756564158296327544206543967604601470280273243986530274175201397604145553839914436813585373210366769089520729407216493968585879570882305876000183386323021634716271447292731369046438892670147141138101110689602511479720764684985971805632170721823069870453170227101174564927773255624793465035625245446704230533813272484973627773749709120782250278260200677197581477369416260323605344229820665760110539556114798521241862789637756851465434437324800474232716519601152952841844211551454691029248154107022190364384790866503767512509568450393551006543734928746813749583154218347978129743291273046155648663697607100851011327419773903468789376)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [129130254632876104209232397100165873573901595772349608403409198835204198868583873306163365097291324240643075802,15456547098337431216864321049670585202748435180441739654015729440538738281990939583871372923085274321366984,1037271317181201697710334806724991880039947513880636676142491000583181709337104618614377949096769910035615378943989,4671980257054752700250300796181424599964558705263631381088719194284019861784386088902475183665896836463788934248787554236557799423]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 26117315352742584003340851093960743399673191572275774418911617513264394136371826067194370507391773237980779105080147057265571489445851570945345283971740775355502743216344505102551679462558476842754870391598588259397203294369626414211504902700559274779395060489439711050626206363412162418688312722254817530589090999295179012801388381110834752202509764355162945008483885043887671877729024525851860802002670745853345797944784166332761213506708976825796781420200848845990187667093102600309236819976247054578772134673481317693561870009072808809113683354328534707581955253660488381244451611325087161603091323762166607726623481848942007871462823364565395996460223424921824688441032275606792378068493492674769579923421365208941561021628193232901032043951616782251866351667365834795259743823119370679138888319416189040263361090313617071193001894833004638830643331250878571803137364085453555706224193081429842699595898101669683674730477319234330811388087048509427473723743212376938989483105958763429809316214177070833920546178821824926046284395579193734647532162878707769131027168217835813251629956660144565974113511245021742013607606654778177360727783411061436937792567223634845193842406832832236711044908178359016613600324541473242044428164468266512161181801477509493768184673825932471359330339601600020827984078677515838672607653032576303574053463081699192294048838833665306480696167579315766942573190669008296653076511363684429800117254701042323274937758455250483310035951417842331753408059981431914738014755618724331418743677701246298235338883200687502815802133842940615735118049092687604792810149167963938035649348638772681304870909960499095218714823425818043190293086079978693266514619938052481836654566593804477636620985758317721813249777617149179315289349760459212410319694221390094242241384578120823406786048365432210142699583134994692325682045748522532877064061126539848063816261679146154063627911813156038670466851867950075398421378147013701248696650308183234794975517968378071358770684496222926784074604804817406858152845729557239635083050547314630544409630180017488822311126089750647795559099246692734011344569507851655084532376177965403812785569117562573215473202506421146585844741990690360193144491512016785233004581331213711713992315045866323547313697451372965853042269619383955510252343283438922095723355722495757756662396603627807553326018879437756111642150595098268428784018938325437805642491992538775582103143086822518753982206411394642232623795040398007524848572782887814766787292151159204865925028221936664241447108873609105207527859709375594225161844956449091904777100703730866852405508314497393735125802465726563399671824520275233282804896599182195213381556569570269552251869465251025418085466070949455982459734738990809419660205460769259848772950807149910242617422110327582940337470286437357878219667562)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [15456547099071766401981335978582380414604358581910083802546862762686286152715032000025061859368603110977856,1037271317163283740173507733929014083714837512917050885575864759015344839407027006194870901440365363351757166588379,4671454717458674382631854897971296255522762519790015468228750715562960278812510581969643555601644224212144007387561320161734668799]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 774719606561770453179060391468920692493993499300979516205236677540482932451317773610377458528858488058629911314147937550409915776725254098613356355359670013087172484216520980185383208655421158567926173313667274433039616960104395693661586004353896981196551745262398403907406026832367579073313993206870284360998243202123197316173353592063230784891064249456503501979605595928314494036322779908603002642950241287785295787686977511607523837698164093462344360005952364921648059759494774410722273056510067842444652687437864306751837205454147739898074136735728351628023566065885510554727532065383938119245572527666947871217770755621331358356949123518790795496909995986670204979900620310141280287222295882283143815255871903987585638164067168954475219309599906171998713064115421312397906107150559367303123621485392490703960498357235020706953801945165020901791593808045783222312778330691373138009661336108196059087292039431521494867648805542629161412648855875130152222242086334793616533196102406059898711124023145969933133141587405329961655371451136907002372482422462549268306207978754544599135510443194142894165652788498336846741516728074665304028632601105477198734887843607651818082157752373603128697971975541224656993415486360969219119424050456317929747246063412288125699207432571009580231376942669239117628356177734271425572263423250095890741166737627123910142349177332532139443322433172696367897769615682403646793212894786388688383615205491038151885433508458615887989139175632872724247929428267086493847088364937667654214768301114650761439090996956470163868245261350526324171514262352909525605833472721832034785367128860523947279204289602316052518810594464023128740411000425542032263905298451616296789781887525459381968991437657472007207672406493167864980236288317758167919758001295886343509136780524445065519683640116673736974183247095362194497361441719604144002184508105713900853335576800361862932106650639150995957399758127534865729669768321254225541317578023560132858112565726619094741480243676546683490289914368701723715311359636580430372042314839361826652967129674922844039534737222264062135089789117093753382537241079689335666130381704707864548955456861633276170460973471829201731578382965845496220843925171254245466435713214270661800981928250343164444973819454920148245463005362476674515061890578643128241115001864528427129777865272702708643839668538435827083355168157859142138369159164320494116037923540992745348231296624916061052584703483445724179296089134359704879434499141313746688769781363484682880609040792468151102584490748950418514001707237347313248202044456909592678040096969761336998175113251102924357774650910684922421142680203705816131409668545449559792023262821861077030845947651596017209002184563911970142311434689378277886547091363025166894022727721861335664215416804387354421484487074077)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8377999072797828053197015064234343553384207603985490517443227387669835801962680157763530871910999]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 88 s17 12800 (Replay.Compact.unpack 88 12800 1145533917352959121737890783852784555987264867066453394474980186167100798803745296880782133133042277876382690313275756681101299056662867798577121364044837996868351934093521301419631028469220907168341174972202122092614933901639835176564174222196653064004107159756916486406113135308980226737722916970403831448175737443442771048446452413492784981448000000110172561511555637825822218756809815558740697115781980049601267988145979271311250777686542836160105829084304298920339659534290823153380)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345755866212204890666336302613214484060052248650653831278433927752 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 12887
  rw [show get s18 12887 = 3618503004345755866212204890666336302613214484060052248650653831278433927752 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345755866212204890666336302613214484060052248650653831278433927752)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b14 : f 14 = true)
    (b17 : f 17 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b79 : f 79 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345755866212204890666336302613214484060052248650653831278433927752 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345755866212204890666336302613214484060052248650653831278433927752 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=29 ∨ z.val=34 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=152 ∨ z.val=155 ∨ z.val=158 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b14,b17,b22,b26,b29,b33,b49,b51,b61,b65,b67,b76,b77,b79,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
    exact eq.mpr (j10.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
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
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b14 b17 b22 b26 b29 b33 b49 b51 b61 b65 b67 b76 b77 b79 b86 b90 b102 b113 b125
