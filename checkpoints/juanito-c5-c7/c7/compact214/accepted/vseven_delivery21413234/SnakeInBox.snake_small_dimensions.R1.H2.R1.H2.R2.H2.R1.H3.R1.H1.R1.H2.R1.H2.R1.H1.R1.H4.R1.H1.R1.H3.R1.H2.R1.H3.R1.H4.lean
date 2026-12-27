import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 100615582834823)) (leaf 58186665)) (.fork (.fork (leaf 4456873) (leaf 140202699579551)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4260113) (leaf 131404458745903)) (leaf 54628696190)) (.fork (.fork (leaf 54712833) (leaf 1064700371882249584611865968782)) (leaf 70925010280481)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 119311039013063)) (leaf 43219853397)) (.fork (.fork (leaf 4538777) (leaf 827006209981051255601953849414)) (leaf 53331750412361))) (.fork (.fork (.fork (leaf 4407751) (leaf 138001260044443)) (leaf 457335431929)) (.fork (.fork (leaf 56515293) (leaf 1247920940039705221736103870584)) (leaf 85218258296859))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 106114751783085)) (leaf 58399683)) (.fork (.fork (leaf 4489617) (leaf 688339998553290462583100424198)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4325659) (leaf 134705812644067)) (leaf 450892194535)) (.fork (.fork (leaf 55794309) (leaf 1143928535577249675704961974350)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 124802288115811)) (leaf 49796268086)) (.fork (.fork (leaf 53746059) (leaf 990405230067978467210733617168)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424185) (leaf 138005287166179)) (leaf 464852542219)) (.fork (leaf 57269049) (leaf 96210556149775))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 103915996749877)) (leaf 58384713)) (.fork (.fork (leaf 4473241) (leaf 140204578824415)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4276565) (leaf 132507057823917)) (leaf 442166977231)) (.fork (.fork (leaf 55073325) (leaf 1109271653573455062323789299776)) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 121506840682651)) (leaf 46173003905)) (.fork (.fork (leaf 5014111) (leaf 871577491081897872010833952800)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4424081) (leaf 138004481728683)) (leaf 461630923525)) (.fork (leaf 56908557) (leaf 91819355463811))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,(endC h 35 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 113812943986823)) (leaf 41877512257)) (.fork (.fork (leaf 4506025) (leaf 812149115899509319876720771140)) (leaf 43435743043599))) (.fork (.fork (.fork (leaf 4366867) (leaf 136904835899593)) (leaf 454113813233)) (.fork (.fork (leaf 56154801) (leaf 1193447346517305449837751713954)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 130303738880045)) (leaf 51944013910)) (.fork (.fork (leaf 54352341) (leaf 1010224360840251973481320742936)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440533) (leaf 139105066770555)) (leaf 472101184289)) (.fork (leaf 57662313) (leaf 97318390046765))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 101717107974297)) (leaf 58384669)) (.fork (.fork (leaf 4456927) (leaf 140204577906811)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4260175) (leaf 132505178595473)) (leaf 440421933773)) (.fork (.fork (leaf 54893079) (leaf 1084509830362490931463398277174)) (leaf 70925010329633)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 120407060602907)) (leaf 44025258081)) (.fork (.fork (leaf 4555259) (leaf 841863304062557165278745624596)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4407779) (leaf 138003407790235)) (leaf 460020114175)) (.fork (.fork (leaf 56711925) (leaf 1257824460501553204927940493436)) (leaf 88521223381137))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 106115691372719)) (leaf 39058595863)) (.fork (.fork (leaf 4489713) (leaf 732911281978543932467369525284)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4342043) (leaf 136903761928345)) (leaf 452503003883)) (.fork (.fork (leaf 55974555) (leaf 1168690358751333830316596461656)) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 128107668906183)) (leaf 51004375112)) (.fork (.fork (leaf 53959077) (leaf 1010214688548219814063071363096)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4440477) (leaf 139104396091565)) (leaf 470490374939)) (.fork (leaf 57465681) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 105015642808479)) (leaf 58384727)) (.fork (.fork (leaf 4473305) (leaf 140204713140347)) (leaf 26941189365801))) (.fork (.fork (.fork (leaf 4301323) (leaf 134702322327605)) (leaf 443777786579)) (.fork (.fork (leaf 55417431) (leaf 1129071441200555326253214793800)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124801482776611)) (leaf 48051224604)) (.fork (.fork (leaf 53002939) (leaf 935920755438411884356153589818)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4424133) (leaf 138005018271867)) (leaf 463241732871)) (.fork (leaf 57088803) (leaf 95118829920301))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 118207768879239)) (leaf 42686259806)) (.fork (.fork (leaf 4522433) (leaf 822053845287203942044074016780)) (leaf 53331750363153))) (.fork (.fork (.fork (leaf 4407727) (leaf 136905641205941)) (leaf 455724622579)) (.fork (.fork (leaf 56335047) (leaf 1228113899115955198962762645616)) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 130307766132963)) (leaf 53689057392)) (.fork (.fork (leaf 54532587) (leaf 1049828770395719859609753681960)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440573) (leaf 140200551768223)) (leaf 473711993635)) (.fork (leaf 57990033) (leaf 99516339658901))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 101716972740661)) (leaf 58219437)) (.fork (.fork (leaf 4456897) (leaf 140203907735727)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4260129) (leaf 132503030849709)) (leaf 437334549187)) (.fork (.fork (leaf 54860307) (leaf 1079557465668652625655670014100)) (leaf 70925010313249)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 119311307448473)) (leaf 43756789853)) (.fork (.fork (leaf 4555249) (leaf 836910939368709853920291733522)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4407759) (leaf 138001394393243)) (leaf 458677773053)) (.fork (.fork (leaf 56548065) (leaf 1247920940039705221737177874552)) (leaf 87421443301511))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 106115557138605)) (leaf 38521659407)) (.fork (.fork (leaf 4489665) (leaf 703197093815532109814848192524)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4325755) (leaf 135804653068487)) (leaf 451160662759)) (.fork (.fork (leaf 55827081) (leaf 1148880900271092483464258715728)) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 125908377215173)) (leaf 50467438656)) (.fork (.fork (leaf 53926305) (leaf 990414902064898750246514917392)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4432411) (leaf 139103053717661)) (leaf 467671458581)) (.fork (leaf 57432909) (leaf 96216999387271))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 105014166282395)) (leaf 58384719)) (.fork (.fork (leaf 4473285) (leaf 140204578889951)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4292941) (leaf 133606032564323)) (leaf 443509318355)) (.fork (.fork (leaf 55237185) (leaf 1119161876109595754168954421316)) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 122609573945543)) (leaf 47245819920)) (.fork (.fork (leaf 5021876) (leaf 901291679798411096616602468428)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4424105) (leaf 138004616012003)) (leaf 462973264647)) (.fork (leaf 57056031) (leaf 95115071070253))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,(endC h 38 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 114912858284177)) (leaf 42414448713)) (.fork (.fork (leaf 4506097) (leaf 817101480593356630685620125706)) (leaf 53328528777233))) (.fork (.fork (.fork (leaf 4407707) (leaf 136905372803273)) (leaf 455456154355)) (.fork (.fork (leaf 56187573) (leaf 1223161534459014884902752075886)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 130304812884013)) (leaf 52883652708)) (.fork (.fork (leaf 54499815) (leaf 1020129090227928585098253926428)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4440547) (leaf 139105067163771)) (leaf 472369652513)) (.fork (leaf 57826173) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 102815008776219)) (leaf 58384685)) (.fork (.fork (leaf 4456953) (leaf 140204578660475)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4268551) (leaf 132506789388457)) (leaf 441898509007)) (.fork (.fork (leaf 55040553) (leaf 1104319288916514748262704726078)) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 120409073868827)) (leaf 45501833335)) (.fork (.fork (leaf 4972718) (leaf 846815668756404478836625424406)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4407799) (leaf 138004481400955)) (leaf 460288582399)) (.fork (.fork (leaf 56875785) (leaf 2832537685053138941085243776625896084418019386)) (leaf 88521357598865))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 109411541508227)) (leaf 40266702889)) (.fork (.fork (leaf 4497955) (leaf 767577834835439091427274178582)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4358445) (leaf 136903762043033)) (leaf 452771472107)) (.fork (.fork (leaf 56007327) (leaf 1178595087991454503742496931932)) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 129207986053219)) (leaf 51407077454)) (.fork (.fork (leaf 54319569) (leaf 1010224360840220446634527490072)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4440501) (leaf 139104933028021)) (leaf 470758843163)) (.fork (leaf 57629541) (leaf 96218744414255))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 106113677893785)) (leaf 58384743)) (.fork (.fork (leaf 4473317) (leaf 668530540958528860065840054278)) (leaf 31339772813353))) (.fork (.fork (.fork (leaf 4309323) (leaf 134705544077493)) (leaf 445120127705)) (.fork (.fork (leaf 55450203) (leaf 1134023806189555049689116655690)) (leaf 70926889590881)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 124801482793059)) (leaf 48453926946)) (.fork (.fork (leaf 53565813) (leaf 965653078595662189055595044870)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4424165) (leaf 138005018599603)) (leaf 464584073995)) (.fork (leaf 57236277) (leaf 96210421866511))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 119307817394325)) (leaf 42951385169)) (.fork (.fork (leaf 4530727) (leaf 827006209981051255601953816590)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4407735) (leaf 137997233119323)) (leaf 457066963705)) (.fork (.fork (leaf 56367819) (leaf 1242968575345848894931856703606)) (leaf 85214097530891)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 131403384971311)) (leaf 54225993848)) (.fork (.fork (leaf 54680061) (leaf 1049843277800734667185996234792)) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4456857) (leaf 140200686117039)) (leaf 473980461859)) (.fork (leaf 58022805) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 100617059360903)) (leaf 58203051)) (.fork (.fork (leaf 4456887) (leaf 140203773255855)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4260119) (leaf 132503030833297)) (leaf 435857973953)) (.fork (.fork (leaf 54843921) (leaf 1074605100974805312646807699506)) (leaf 70925010280529)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 119311307415701)) (leaf 43488321625)) (.fork (.fork (leaf 4538779) (leaf 836910939368709852820780105746)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407755) (leaf 138001260109979)) (leaf 458543538941)) (.fork (.fork (leaf 56531679) (leaf 1247920940039705221737177612408)) (leaf 86322064891931))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 106115288703129)) (leaf 38118957065)) (.fork (.fork (leaf 4489627) (leaf 698225385127853240133640929290)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4325661) (leaf 134706081079523)) (leaf 451026428647)) (.fork (.fork (leaf 55810695) (leaf 1148880900271092483464258256976)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 125906229502117)) (leaf 50064736314)) (.fork (.fork (leaf 53762445) (leaf 990414902064831194602836918288)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424189) (leaf 139100905971885)) (leaf 467537224469)) (.fork (leaf 57285435) (leaf 96214716899343))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 103915996946589)) (leaf 58384717)) (.fork (.fork (leaf 4473257) (leaf 140204578857083)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4292893) (leaf 132507191861423)) (leaf 443375084243)) (.fork (.fork (leaf 55220799) (leaf 1109271653573455062324326301760)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 121510599237829)) (leaf 46843117578)) (.fork (.fork (leaf 5021748) (leaf 886434585716887172541300916262)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4424089) (leaf 138004481728715)) (leaf 461765157637)) (.fork (leaf 56924943) (leaf 92919001325703))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 114912455614661)) (leaf 42280214599)) (.fork (.fork (leaf 4506065) (leaf 817101480593356629586108497930)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4407687) (leaf 136905372803241)) (leaf 454248047345)) (.fork (.fork (leaf 56171187) (leaf 1198399711211152762293703704676)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 130304007577645)) (leaf 52212482138)) (.fork (.fork (leaf 54483429) (leaf 1015176725534081272640691126410)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440541) (leaf 139105067032699)) (leaf 472235418401)) (.fork (leaf 57809787) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 102814874558491)) (leaf 58384681)) (.fork (.fork (leaf 4456945) (leaf 140204578398331)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4260193) (leaf 132505178595529)) (leaf 440556167885)) (.fork (.fork (leaf 55024167) (leaf 1084509830362490931464203714710)) (leaf 70925010329693)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 120407194820635)) (leaf 44562194537)) (.fork (.fork (leaf 4563499) (leaf 841863304062557166928214392852)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407791) (leaf 138003407855771)) (leaf 460154348287)) (.fork (.fork (leaf 56728311) (leaf 2431034422976244434814670925645829369170640906)) (leaf 88521223397517))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(endC h 19 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 107211444477955)) (leaf 39729766433)) (.fork (.fork (leaf 4489725) (leaf 742796666782183246296282071052)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4342093) (leaf 136903762026649)) (leaf 452637237995)) (.fork (.fork (leaf 55990941) (leaf 1178586625400023222798062420060)) (leaf 70927023824959)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 128107668971721)) (leaf 51272843340)) (.fork (.fork (leaf 54303183) (leaf 1010224359954776731096469012504)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4440493) (leaf 139104664461493)) (leaf 470624609051)) (.fork (leaf 57613155) (leaf 96218744217647))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 106113677861009)) (leaf 58384737)) (.fork (.fork (leaf 4473315) (leaf 653673446877058986333161201670)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4309293) (leaf 134702859460661)) (leaf 444985893593)) (.fork (.fork (leaf 55433817) (leaf 1129071441495703231432567619656)) (leaf 70926889525345)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 124801482776643)) (leaf 48185458718)) (.fork (.fork (leaf 53188935) (leaf 950815326183454880137596502080)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4424157) (leaf 138005018534011)) (leaf 464449839883)) (.fork (leaf 57105189) (leaf 95119232573485))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,(endC h 47 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 119307280507029)) (leaf 42817151055)) (.fork (.fork (leaf 4522489) (leaf 822053845287203943693542785036)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4407731) (leaf 137997098901595)) (leaf 455858856691)) (.fork (.fork (leaf 56351433) (leaf 1228113899115955198964373258352)) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 131403384938543)) (leaf 53823291506)) (.fork (.fork (leaf 54663675) (leaf 1049843277505555235159850156072)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456849) (leaf 140200551833775)) (leaf 473846227747)) (.fork (leaf 58006419) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 101716973658265)) (leaf 58383297)) (.fork (.fork (leaf 4456905) (leaf 140204444672183)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4260137) (leaf 132505178546321)) (leaf 437468783299)) (.fork (.fork (leaf 54876693) (leaf 1084492905179650891422031331382)) (leaf 70925010313297)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 120406925860891)) (leaf 43891023967)) (.fork (.fork (leaf 4555257) (leaf 841863303177095435342177665044)) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4407775) (leaf 138001528610971)) (leaf 458812007165)) (.fork (.fork (leaf 56695539) (leaf 1252872095844639916863203786938)) (leaf 87421711769627))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 106115691307167)) (leaf 38655893521)) (.fork (.fork (leaf 4489693) (leaf 713101822022495500225963294736)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4334095) (leaf 136901614280857)) (leaf 452368769771)) (.fork (.fork (leaf 55958169) (leaf 1158785629363652716748094996564)) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 127008827564131)) (leaf 50601672770)) (.fork (.fork (leaf 53942691) (leaf 990414902064898750246649135120)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4440461) (leaf 139104127590573)) (leaf 467805692693)) (.fork (leaf 57449295) (leaf 96217938911367))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 105015105904687)) (leaf 58384725)) (.fork (.fork (leaf 4473289) (leaf 140204578889967)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4292987) (leaf 133606435217507)) (leaf 443643552467)) (.fork (.fork (leaf 55401045) (leaf 1124119076801887445821395845190)) (leaf 70926621089889)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 122610110881991)) (leaf 47380054034)) (.fork (.fork (leaf 5218508) (leaf 911196408632676376074215096368)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4424129) (leaf 138004750229731)) (leaf 463107498759)) (.fork (leaf 57072417) (leaf 95118293082253))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 117110136316053)) (leaf 42548682827)) (.fork (.fork (leaf 4522393) (leaf 822053844696854088489839919116)) (leaf 53330676293661))) (.fork (.fork (.fork (leaf 4407711) (leaf 136905372803301)) (leaf 455590388467)) (.fork (.fork (leaf 56318661) (leaf 1228113899115946189564484649072)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 130307497681093)) (leaf 53286355050)) (.fork (.fork (leaf 54516201) (leaf 1025081454921766890906921844766)) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4440549) (leaf 139105067229307)) (leaf 473577759523)) (.fork (leaf 57842559) (leaf 99513654517813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 103915459813421)) (leaf 58384705)) (.fork (.fork (leaf 4465183) (leaf 140204578791547)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4276563) (leaf 132506789388489)) (leaf 442032743119)) (.fork (.fork (leaf 55056939) (leaf 1109271653573446052925511303232)) (leaf 70926084087889)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 121506572230797)) (leaf 45636067449)) (.fork (.fork (leaf 5014110) (leaf 846815668756404478836625522710)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4407803) (leaf 138004481663099)) (leaf 461496689413)) (.fork (leaf 56892171) (leaf 89619258433539))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 113811198697607)) (leaf 41206341687)) (.fork (.fork (leaf 4506001) (leaf 792339655980340863884071403552)) (leaf 43433863553039))) (.fork (.fork (.fork (leaf 4358523) (leaf 136904835899561)) (leaf 453979579121)) (.fork (.fork (leaf 56138415) (leaf 1183547452611514839356069757022)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 130303738617901)) (leaf 51809779796)) (.fork (.fork (leaf 54335955) (leaf 1010224360840251973481186525208)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4440517) (leaf 139105066262651)) (leaf 470893077275)) (.fork (leaf 57645927) (leaf 97318389293101))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 106113677910169)) (leaf 58384753)) (.fork (.fork (leaf 4473337) (leaf 673482905652448238364382052364)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4309325) (leaf 134705544192197)) (leaf 445254361817)) (.fork (.fork (leaf 55777923) (leaf 1143928535060736335292688089166)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 124801751244899)) (leaf 48856629288)) (.fork (.fork (leaf 53582199) (leaf 980510172086854270676569718796)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4424177) (leaf 138005152948451)) (leaf 464718308107)) (.fork (leaf 57252663) (leaf 96210421899279))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 119311039013061)) (leaf 43085619283)) (.fork (.fork (leaf 4538769) (leaf 827006209981051255601953849358)) (leaf 53331750412305))) (.fork (.fork (.fork (leaf 4407743) (leaf 137997233135739)) (leaf 457201197817)) (.fork (.fork (leaf 56498907) (leaf 1247920940039696207939779362936)) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 131403519221807)) (leaf 54494462076)) (.fork (.fork (leaf 54696447) (leaf 1059748007188411278803332268172)) (leaf 70925010214945))) (.fork (.fork (.fork (leaf 4456863) (leaf 140202699514015)) (leaf 475188568873)) (.fork (leaf 58039191) (leaf 99517816152117))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 100615582834823)) (leaf 58186665)) (.fork (.fork (leaf 4456873) (leaf 140202699579551)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4260113) (leaf 131404458745903)) (leaf 54628696190)) (.fork (.fork (leaf 54712833) (leaf 1064700371882249584611865968782)) (leaf 70925010280481)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 119311039013063)) (leaf 43219853397)) (.fork (.fork (leaf 4538777) (leaf 827006209981051255601953849414)) (leaf 53331750412361))) (.fork (.fork (.fork (leaf 4407751) (leaf 138001260044443)) (leaf 457335431929)) (.fork (.fork (leaf 56515293) (leaf 1247920940039705221736103870584)) (leaf 85218258296859))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 106114751783085)) (leaf 58399683)) (.fork (.fork (leaf 4489617) (leaf 688339998553290462583100424198)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4325659) (leaf 134705812644067)) (leaf 450892194535)) (.fork (.fork (leaf 55794309) (leaf 1143928535577249675704961974350)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 124802288115811)) (leaf 49796268086)) (.fork (.fork (leaf 53746059) (leaf 990405230067978467210733617168)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424185) (leaf 138005287166179)) (leaf 464852542219)) (.fork (leaf 57269049) (leaf 96210556149775)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 103915996749877)) (leaf 58384713)) (.fork (.fork (leaf 4473241) (leaf 140204578824415)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4276565) (leaf 132507057823917)) (leaf 442166977231)) (.fork (.fork (leaf 55073325) (leaf 1109271653573455062323789299776)) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 121506840682651)) (leaf 46173003905)) (.fork (.fork (leaf 5014111) (leaf 871577491081897872010833952800)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4424081) (leaf 138004481728683)) (leaf 461630923525)) (.fork (leaf 56908557) (leaf 91819355463811))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 113812943986823)) (leaf 41877512257)) (.fork (.fork (leaf 4506025) (leaf 812149115899509319876720771140)) (leaf 43435743043599))) (.fork (.fork (.fork (leaf 4366867) (leaf 136904835899593)) (leaf 454113813233)) (.fork (.fork (leaf 56154801) (leaf 1193447346517305449837751713954)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 130303738880045)) (leaf 51944013910)) (.fork (.fork (leaf 54352341) (leaf 1010224360840251973481320742936)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4440533) (leaf 139105066770555)) (leaf 472101184289)) (.fork (leaf 57662313) (leaf 97318390046765))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 101717107974297)) (leaf 58384669)) (.fork (.fork (leaf 4456927) (leaf 140204577906811)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4260175) (leaf 132505178595473)) (leaf 440421933773)) (.fork (.fork (leaf 54893079) (leaf 1084509830362490931463398277174)) (leaf 70925010329633)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 120407060602907)) (leaf 44025258081)) (.fork (.fork (leaf 4555259) (leaf 841863304062557165278745624596)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4407779) (leaf 138003407790235)) (leaf 460020114175)) (.fork (.fork (leaf 56711925) (leaf 1257824460501553204927940493436)) (leaf 88521223381137))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 106115691372719)) (leaf 39058595863)) (.fork (.fork (leaf 4489713) (leaf 732911281978543932467369525284)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4342043) (leaf 136903761928345)) (leaf 452503003883)) (.fork (.fork (leaf 55974555) (leaf 1168690358751333830316596461656)) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 128107668906183)) (leaf 51004375112)) (.fork (.fork (leaf 53959077) (leaf 1010214688548219814063071363096)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4440477) (leaf 139104396091565)) (leaf 470490374939)) (.fork (leaf 57465681) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 105015642808479)) (leaf 58384727)) (.fork (.fork (leaf 4473305) (leaf 140204713140347)) (leaf 26941189365801))) (.fork (.fork (.fork (leaf 4301323) (leaf 134702322327605)) (leaf 443777786579)) (.fork (.fork (leaf 55417431) (leaf 1129071441200555326253214793800)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124801482776611)) (leaf 48051224604)) (.fork (.fork (leaf 53002939) (leaf 935920755438411884356153589818)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4424133) (leaf 138005018271867)) (leaf 463241732871)) (.fork (leaf 57088803) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 118207768879239)) (leaf 42686259806)) (.fork (.fork (leaf 4522433) (leaf 822053845287203942044074016780)) (leaf 53331750363153))) (.fork (.fork (.fork (leaf 4407727) (leaf 136905641205941)) (leaf 455724622579)) (.fork (.fork (leaf 56335047) (leaf 1228113899115955198962762645616)) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 130307766132963)) (leaf 53689057392)) (.fork (.fork (leaf 54532587) (leaf 1049828770395719859609753681960)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440573) (leaf 140200551768223)) (leaf 473711993635)) (.fork (leaf 57990033) (leaf 99516339658901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 101716972740661)) (leaf 58219437)) (.fork (.fork (leaf 4456897) (leaf 140203907735727)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4260129) (leaf 132503030849709)) (leaf 437334549187)) (.fork (.fork (leaf 54860307) (leaf 1079557465668652625655670014100)) (leaf 70925010313249)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 119311307448473)) (leaf 43756789853)) (.fork (.fork (leaf 4555249) (leaf 836910939368709853920291733522)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4407759) (leaf 138001394393243)) (leaf 458677773053)) (.fork (.fork (leaf 56548065) (leaf 1247920940039705221737177874552)) (leaf 87421443301511))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 106115557138605)) (leaf 38521659407)) (.fork (.fork (leaf 4489665) (leaf 703197093815532109814848192524)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4325755) (leaf 135804653068487)) (leaf 451160662759)) (.fork (.fork (leaf 55827081) (leaf 1148880900271092483464258715728)) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 125908377215173)) (leaf 50467438656)) (.fork (.fork (leaf 53926305) (leaf 990414902064898750246514917392)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4432411) (leaf 139103053717661)) (leaf 467671458581)) (.fork (leaf 57432909) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 105014166282395)) (leaf 58384719)) (.fork (.fork (leaf 4473285) (leaf 140204578889951)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4292941) (leaf 133606032564323)) (leaf 443509318355)) (.fork (.fork (leaf 55237185) (leaf 1119161876109595754168954421316)) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 122609573945543)) (leaf 47245819920)) (.fork (.fork (leaf 5021876) (leaf 901291679798411096616602468428)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4424105) (leaf 138004616012003)) (leaf 462973264647)) (.fork (leaf 57056031) (leaf 95115071070253))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 114912858284177)) (leaf 42414448713)) (.fork (.fork (leaf 4506097) (leaf 817101480593356630685620125706)) (leaf 53328528777233))) (.fork (.fork (.fork (leaf 4407707) (leaf 136905372803273)) (leaf 455456154355)) (.fork (.fork (leaf 56187573) (leaf 1223161534459014884902752075886)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 130304812884013)) (leaf 52883652708)) (.fork (.fork (leaf 54499815) (leaf 1020129090227928585098253926428)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4440547) (leaf 139105067163771)) (leaf 472369652513)) (.fork (leaf 57826173) (leaf 97318524526761))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 102815008776219)) (leaf 58384685)) (.fork (.fork (leaf 4456953) (leaf 140204578660475)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4268551) (leaf 132506789388457)) (leaf 441898509007)) (.fork (.fork (leaf 55040553) (leaf 1104319288916514748262704726078)) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 120409073868827)) (leaf 45501833335)) (.fork (.fork (leaf 4972718) (leaf 846815668756404478836625424406)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4407799) (leaf 138004481400955)) (leaf 460288582399)) (.fork (.fork (leaf 56875785) (leaf 2832537685053138941085243776625896084418019386)) (leaf 88521357598865))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 109411541508227)) (leaf 40266702889)) (.fork (.fork (leaf 4497955) (leaf 767577834835439091427274178582)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4358445) (leaf 136903762043033)) (leaf 452771472107)) (.fork (.fork (leaf 56007327) (leaf 1178595087991454503742496931932)) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 129207986053219)) (leaf 51407077454)) (.fork (.fork (leaf 54319569) (leaf 1010224360840220446634527490072)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4440501) (leaf 139104933028021)) (leaf 470758843163)) (.fork (leaf 57629541) (leaf 96218744414255)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 106113677893785)) (leaf 58384743)) (.fork (.fork (leaf 4473317) (leaf 668530540958528860065840054278)) (leaf 31339772813353))) (.fork (.fork (.fork (leaf 4309323) (leaf 134705544077493)) (leaf 445120127705)) (.fork (.fork (leaf 55450203) (leaf 1134023806189555049689116655690)) (leaf 70926889590881)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 124801482793059)) (leaf 48453926946)) (.fork (.fork (leaf 53565813) (leaf 965653078595662189055595044870)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4424165) (leaf 138005018599603)) (leaf 464584073995)) (.fork (leaf 57236277) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 119307817394325)) (leaf 42951385169)) (.fork (.fork (leaf 4530727) (leaf 827006209981051255601953816590)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4407735) (leaf 137997233119323)) (leaf 457066963705)) (.fork (.fork (leaf 56367819) (leaf 1242968575345848894931856703606)) (leaf 85214097530891)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 131403384971311)) (leaf 54225993848)) (.fork (.fork (leaf 54680061) (leaf 1049843277800734667185996234792)) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4456857) (leaf 140200686117039)) (leaf 473980461859)) (.fork (leaf 58022805) (leaf 99517815234611))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 100617059360903)) (leaf 58203051)) (.fork (.fork (leaf 4456887) (leaf 140203773255855)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4260119) (leaf 132503030833297)) (leaf 435857973953)) (.fork (.fork (leaf 54843921) (leaf 1074605100974805312646807699506)) (leaf 70925010280529)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 119311307415701)) (leaf 43488321625)) (.fork (.fork (leaf 4538779) (leaf 836910939368709852820780105746)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407755) (leaf 138001260109979)) (leaf 458543538941)) (.fork (.fork (leaf 56531679) (leaf 1247920940039705221737177612408)) (leaf 86322064891931))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 106115288703129)) (leaf 38118957065)) (.fork (.fork (leaf 4489627) (leaf 698225385127853240133640929290)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4325661) (leaf 134706081079523)) (leaf 451026428647)) (.fork (.fork (leaf 55810695) (leaf 1148880900271092483464258256976)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 125906229502117)) (leaf 50064736314)) (.fork (.fork (leaf 53762445) (leaf 990414902064831194602836918288)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424189) (leaf 139100905971885)) (leaf 467537224469)) (.fork (leaf 57285435) (leaf 96214716899343)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 103915996946589)) (leaf 58384717)) (.fork (.fork (leaf 4473257) (leaf 140204578857083)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4292893) (leaf 132507191861423)) (leaf 443375084243)) (.fork (.fork (leaf 55220799) (leaf 1109271653573455062324326301760)) (leaf 70926620958785)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 121510599237829)) (leaf 46843117578)) (.fork (.fork (leaf 5021748) (leaf 886434585716887172541300916262)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4424089) (leaf 138004481728715)) (leaf 461765157637)) (.fork (leaf 56924943) (leaf 92919001325703))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 114912455614661)) (leaf 42280214599)) (.fork (.fork (leaf 4506065) (leaf 817101480593356629586108497930)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4407687) (leaf 136905372803241)) (leaf 454248047345)) (.fork (.fork (leaf 56171187) (leaf 1198399711211152762293703704676)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 130304007577645)) (leaf 52212482138)) (.fork (.fork (leaf 54483429) (leaf 1015176725534081272640691126410)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4440541) (leaf 139105067032699)) (leaf 472235418401)) (.fork (leaf 57809787) (leaf 97318524526737))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 102814874558491)) (leaf 58384681)) (.fork (.fork (leaf 4456945) (leaf 140204578398331)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4260193) (leaf 132505178595529)) (leaf 440556167885)) (.fork (.fork (leaf 55024167) (leaf 1084509830362490931464203714710)) (leaf 70925010329693)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 120407194820635)) (leaf 44562194537)) (.fork (.fork (leaf 4563499) (leaf 841863304062557166928214392852)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407791) (leaf 138003407855771)) (leaf 460154348287)) (.fork (.fork (leaf 56728311) (leaf 2431034422976244434814670925645829369170640906)) (leaf 88521223397517))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 107211444477955)) (leaf 39729766433)) (.fork (.fork (leaf 4489725) (leaf 742796666782183246296282071052)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4342093) (leaf 136903762026649)) (leaf 452637237995)) (.fork (.fork (leaf 55990941) (leaf 1178586625400023222798062420060)) (leaf 70927023824959)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 128107668971721)) (leaf 51272843340)) (.fork (.fork (leaf 54303183) (leaf 1010224359954776731096469012504)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4440493) (leaf 139104664461493)) (leaf 470624609051)) (.fork (leaf 57613155) (leaf 96218744217647)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 106113677861009)) (leaf 58384737)) (.fork (.fork (leaf 4473315) (leaf 653673446877058986333161201670)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4309293) (leaf 134702859460661)) (leaf 444985893593)) (.fork (.fork (leaf 55433817) (leaf 1129071441495703231432567619656)) (leaf 70926889525345)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 124801482776643)) (leaf 48185458718)) (.fork (.fork (leaf 53188935) (leaf 950815326183454880137596502080)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4424157) (leaf 138005018534011)) (leaf 464449839883)) (.fork (leaf 57105189) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 119307280507029)) (leaf 42817151055)) (.fork (.fork (leaf 4522489) (leaf 822053845287203943693542785036)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4407731) (leaf 137997098901595)) (leaf 455858856691)) (.fork (.fork (leaf 56351433) (leaf 1228113899115955198964373258352)) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 131403384938543)) (leaf 53823291506)) (.fork (.fork (leaf 54663675) (leaf 1049843277505555235159850156072)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456849) (leaf 140200551833775)) (leaf 473846227747)) (.fork (leaf 58006419) (leaf 99517413531813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 101716973658265)) (leaf 58383297)) (.fork (.fork (leaf 4456905) (leaf 140204444672183)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4260137) (leaf 132505178546321)) (leaf 437468783299)) (.fork (.fork (leaf 54876693) (leaf 1084492905179650891422031331382)) (leaf 70925010313297)))) (.fork (.fork (.fork (.fork (leaf 1105924) (leaf 120406925860891)) (leaf 43891023967)) (.fork (.fork (leaf 4555257) (leaf 841863303177095435342177665044)) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4407775) (leaf 138001528610971)) (leaf 458812007165)) (.fork (.fork (leaf 56695539) (leaf 1252872095844639916863203786938)) (leaf 87421711769627))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 106115691307167)) (leaf 38655893521)) (.fork (.fork (leaf 4489693) (leaf 713101822022495500225963294736)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4334095) (leaf 136901614280857)) (leaf 452368769771)) (.fork (.fork (leaf 55958169) (leaf 1158785629363652716748094996564)) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 127008827564131)) (leaf 50601672770)) (.fork (.fork (leaf 53942691) (leaf 990414902064898750246649135120)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4440461) (leaf 139104127590573)) (leaf 467805692693)) (.fork (leaf 57449295) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 105015105904687)) (leaf 58384725)) (.fork (.fork (leaf 4473289) (leaf 140204578889967)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4292987) (leaf 133606435217507)) (leaf 443643552467)) (.fork (.fork (leaf 55401045) (leaf 1124119076801887445821395845190)) (leaf 70926621089889)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 122610110881991)) (leaf 47380054034)) (.fork (.fork (leaf 5218508) (leaf 911196408632676376074215096368)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4424129) (leaf 138004750229731)) (leaf 463107498759)) (.fork (leaf 57072417) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 117110136316053)) (leaf 42548682827)) (.fork (.fork (leaf 4522393) (leaf 822053844696854088489839919116)) (leaf 53330676293661))) (.fork (.fork (.fork (leaf 4407711) (leaf 136905372803301)) (leaf 455590388467)) (.fork (.fork (leaf 56318661) (leaf 1228113899115946189564484649072)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 130307497681093)) (leaf 53286355050)) (.fork (.fork (leaf 54516201) (leaf 1025081454921766890906921844766)) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4440549) (leaf 139105067229307)) (leaf 473577759523)) (.fork (leaf 57842559) (leaf 99513654517813))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 103915459813421)) (leaf 58384705)) (.fork (.fork (leaf 4465183) (leaf 140204578791547)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4276563) (leaf 132506789388489)) (leaf 442032743119)) (.fork (.fork (leaf 55056939) (leaf 1109271653573446052925511303232)) (leaf 70926084087889)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 121506572230797)) (leaf 45636067449)) (.fork (.fork (leaf 5014110) (leaf 846815668756404478836625522710)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4407803) (leaf 138004481663099)) (leaf 461496689413)) (.fork (leaf 56892171) (leaf 89619258433539))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 113811198697607)) (leaf 41206341687)) (.fork (.fork (leaf 4506001) (leaf 792339655980340863884071403552)) (leaf 43433863553039))) (.fork (.fork (.fork (leaf 4358523) (leaf 136904835899561)) (leaf 453979579121)) (.fork (.fork (leaf 56138415) (leaf 1183547452611514839356069757022)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 130303738617901)) (leaf 51809779796)) (.fork (.fork (leaf 54335955) (leaf 1010224360840251973481186525208)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4440517) (leaf 139105066262651)) (leaf 470893077275)) (.fork (leaf 57645927) (leaf 97318389293101)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 106113677910169)) (leaf 58384753)) (.fork (.fork (leaf 4473337) (leaf 673482905652448238364382052364)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4309325) (leaf 134705544192197)) (leaf 445254361817)) (.fork (.fork (leaf 55777923) (leaf 1143928535060736335292688089166)) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 124801751244899)) (leaf 48856629288)) (.fork (.fork (leaf 53582199) (leaf 980510172086854270676569718796)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4424177) (leaf 138005152948451)) (leaf 464718308107)) (.fork (leaf 57252663) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 119311039013061)) (leaf 43085619283)) (.fork (.fork (leaf 4538769) (leaf 827006209981051255601953849358)) (leaf 53331750412305))) (.fork (.fork (.fork (leaf 4407743) (leaf 137997233135739)) (leaf 457201197817)) (.fork (.fork (leaf 56498907) (leaf 1247920940039696207939779362936)) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 131403519221807)) (leaf 54494462076)) (.fork (.fork (leaf 54696447) (leaf 1059748007188411278803332268172)) (leaf 70925010214945))) (.fork (.fork (.fork (leaf 4456863) (leaf 140202699514015)) (leaf 475188568873)) (.fork (leaf 58039191) (leaf 99517816152117))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9540b482830516057c14345f5800e004c22e803b00860924128848f0b6e042c08780f301ee03e42d985c908ca16aa2f9c0010016001c009801108b611641da83b7079e10ac00b8157005e011c12c825d04ce0a0411183b107660c3c194825304ae05640ad828502ba0a240b382950b9e08e40a681b3059606ac16281a3057e09ac15c819b0556063c0c3817f02ee05bc14e829702d20a3c145825b02be0f9c1e28287050617cc100830b042614dc11e833d06860cec134826d04aa10c41f983cd0ace034407280b3018603142ae859d08f6167a2f9c001000e004c008845d002e055c02180470446094418783290b9e055411c814d03f60bfc17c82f104f212142f9853700d601cc02885d5062a0cac12f8269080e0fa4246857901aa040408980e5021e04b405980f7025215742d984330b6d175612a83cd0baa1224243826d04d20d5c1a685408bab005c021822304a2159c068812f027e039409e814b016a033c09c81450baa16dc1c984b704f917ce00b802f0086088c128823d067a0cec1348255091e0f342db8567028a052c09f45f180020054002801102ae00bc021804705020114128830f06520c342e78239029a09fc2e38307060a033c0fd830b01ca0be410980df03da0bc417581df03ae073c0e481c3037606cc16582c504d614e429b8361047a0d0c13c826d090a124c2dc45ef8002002c00480150006003c0038013000a004422e845b08b20ed41db83cf0856055c0178043008e096412e82670502011412883b107660c3c194830d04a6095c0ac815b050a057414485cf0472053427884cd081a09fc12d8307060a0a3c0fd830b052e0be4109816f03da0bc40bb82eb02fe077c0c381d705c6063c0e78275032a07240cc81c3056e06ec0d081b3035206ac16282cb057e09ac29c853706c208f419e834304f209a41368485091e10bc21884930b76037c07280c3018a16742cf45e78002002c00a800f000e004c002801108ba118422d8459076a0edc1e7842b0086011c12c825d04ce0a04022825107620ecc1878329061a094c12b815902b60a140ae828902ce0a540b6817502fa06140c68193032e0ad42e7815508de11cc23a85ed04f60bdc2f481f904ea128c27384790922179c13f8397071e0e341b18359060e0c140fd82ff06160be413e8213043e07b425385390aae0bac135835f03be075c0e781c9038606ec0d982c503420af415b826903320abc25482a904ca16fc131811f098e04b409285928bdb00040058009002a001c009845d08b611641da83b7079e10ac023825904ba099c14083b107660c3c194825304ae05640ad828502ba0a240b3829502da05d40be8185031a13dc26c849504fe098c13a82a905ca0b8c0cc81cf03be0adc0e482eb0342070c0f681bb03e606cc0fc82c5060a09ac18582130a7117ae0048015000e004c2308281008a0c3410181fd03ea0bec0fd827b060e13dc13f45e98002011c140830f06520b8c2f281df04d60bac29c81ed04260be4185820103f5179e0088281008a0c34273849104fe09e418382f103f60be22f2c0010016002400a80070026116c22c83b5076e0f3c215804704b209741338281008a0ec41d9830d04a6095c0ac815b050a05741448167052a05b40ba817d030a063417282e3039e077c0e482eb038607b40dd82f9036607ec1628307034209fc15b84f103320aa413145e3800e004c22e845f03b20b9c0f0827505da11b413b45db8002002c003801308b611641da83b7079e10ac00b81570086011c12c825d04ce088c12883b10766094c12b815902b60a140ae828902ce0a542e78239029a176c23d849304da0b340d582c503460afc13582b9067a066c13482ab091e063c2db8187025205fc096817702260a742bd825e8bb70054008804304a2173c0aa85db0b72138c06f85c701ca033a2efc02d06ae08ec2ef45e18002002c0048003000e004c22f8461008e0ec41d985590a4602bc05880a88bbf0024001837506de14fa2eec0010012000c023830f06520b2c16681bb058a070c13582df04e60dcc1b785368bb70004005800f000e004c0088459076a0edc1e7801702ae010c023825904ba088c12883b10766094c12b81590b9e055411c814d0b72175c06f810b025205142ec846301ca043c096814b016a03ac089813f0ae615fc1f383ed0ac60954141828702be0a2c0b48297053e097c20385788bb30004005800f076a0edc00b8157001a011c111830f0b9e08e40a680df02160514072810f029602d4073813f0ae6157c1e683e70acd175e000800b000e004c22e8467079e10ac021825104ea16c417180c903be039417580df05e616e413c45d58002002c00a800f000e004c0088459076a0edc1e78043008e096412e825107620ecc129825702b2056c142815d0512059c14a816d02ea05f40c2818d0b9e055413185730b8e0aa41e684e305620994211858e8ba700040058009002a001c009845d08be116c22c83b5076e0f3c215804704b209741338281008a0ec41d9830d04a6095c0ac815b050a05741448167052a05b40ba817d030a063427b84d9092a125c13f826304ea09dc18382a903f606640fa82b705e6068417581a903be06c417181b9039a071c0e045d1800e004c22e846105020114186820303fa0bac17682f303c20bec172827b092a09d22e7c151029d) (ReplayFast.packedGroup 5 0x174c2f382ed03c1174e0048003073e0dcc2f045ef8002002c001800f000e004c22c83b5076e0f3c023825904ba0ec41d9825304ae05640ad828502ba0a240b3829502da05d40be8185031a0654154818f04c6061c206817f04b605dc147816f052d179e000800b001200540038013000a004422e845b08b20ed41db83cf0856055c0178043008e096412e8267050209441d883b3061e0ca4129825702b2056c142815d0512059c14a816d02ea05f40c2818d0b9e08e40a681d503ba0ba40f585e70bde13dc26c8495092e174c2f6827f04c609d415482e505c606640e781df056e072417581a1038607b40d481bb03e606cc16581f9058a0c14135830b06c2084c13c8537090a08f41a185d904da10bc24984310b72037c07280c3018a16742cf45ef8002002c0048015000e004c002801108ba118422d8459076a0edc1e7842b02ae00bc023825904ba099c140804507620ecc1878329061a094c12b815902b60a140ae828902ce0a540b6817502fa06140c685cf0472053413d82f703f217bc13182a9055a06640c882b7031206840c081a902f217c413a82e505c617a42f281cf03be09ac0e482eb06c2070c0f682f303760be413c82cb03f612141008307061609fc10984f50a6e08f41a185d7092609b22f8c0010016001c009801108b610ac0ab82670b9e055411c814d08da118c2f884e309d617cc1c7838d0bb6068c15c82b10ba2108413245db8002011c140830f065206ac16381b304d606ec29b81c30426072418581cf0402075c0fd81df05f207b417545d18002002c003801308b20ed41db83cf002e00ec021804704b20974111824904a20ec41d9825304ae05640ad828502ba0a242e7815503360ac41558265031e108c0c3817f02ee05bc14b828f04b60f1420f858f020a0494087812d01e603e408885c90ad210dc2d545f38002002c00380130022116c22c83b5076e0f3c2158157008e096412e8267050201141d883b3061e0ca4186825304ae080c0ac815b050a057414485cf047205342f981bb038607240e781d703be0bac2e881ed04f20be424281fb060208041858213042a176c29b85dd04d60b1c0d182bf0572066c155818f030e05fc0bb816f052e05a4147828b04b6057c1f382870506175419582690bea122c136832f0bbd176e0178047047a17d42ec826b058e0afc1348339065a0d042ed45d98002002c003801308b611641da83b7079e10ac00b81570086011c12c825d04ce088c12883b10766094c12b81590b9e08e40a6833d06860cec13482bf058206ac15c82cd033609b4155842f0926063c2dc8187028a17640bf814b02ee04fc0b78563052e)) (q (ReplayFast.packedGroup 4 0x116c22c83b5076e0f3c215804704b2097413383b10766094c12b815902b60a140ae82890bde066415b81a10bc607440e581c5037a06d425d83a10a46012c0508073014e01ac04e85d304d60b1416381b3034606ec15c81c303360b7c139844b089a096c131828f05560a5c0c7816f030e05fc0bb45d38002002c003801308be116c015804707620c3c19485d30a7214ec19982370a69178e003801308ba117c2308281008a0c3410181fd03ee07c40ec81e10bc609dc17782ed03c607bc17382fb04ea125413d45e3800e004c22e846105020114186820303fa125c236827b04ea0bec17381ef03d2078a2e7c0010016002400a8003001e001c00980050022117422f846108b610ac0ab802f0086011c1338281008a09441878329061a173c11c814d0bde066415b81a1035206c40dc81c1038e07342e985e10bd6111c1ba836f03de07a40f185e303a2072c0e281bd036a06b40d282bb033a179c13b84d709ea125c23684d304fe09ec13a830705c607ec0ef82f903ca07b417881eb03ce0bdc0f081f905ca0c140e7830b0392084c0e181bb03660b2c0d582c5057e09ac29c853706c208f419e834304f209a41368485085e10c42dc859f01be039406245e78002002c003801308b610ac13385ef03320adc0d081a9036206e40e081c7039a) (q (ReplayFast.packedGroup 1 0x10ac13385e303a2072c0e281bd036a06b40d282bb033a17bc2f085eb0b9e111c1ba836f03de13542f382768bdf00040058009002a000c00780070026) (ReplayFast.packedGroup 0 0x10016002400a8003001e001c009845f08b6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4000000000001000000000001200008240000082000000000400800051000240 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000000001200008240000082000000000400800051000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9ac0928345025a04442f045e780120054003801308ba13bc2ef80d30222039409680cf024a171c2ec846d036209d40dc82e50382073c16e45e58002002400a80070026001422e8043008e094418783110652173c0a98155063e17540f184df09c213dc24a827f04ea0e741bb83a307420b9c13e852503a2129c1c0837f05be14ec0e1826b0bbe0b0c0a081b102960b440a385c10956152c13745d78002002c004800700260014008846108b610ac00f81570086011c1338281008a0944187831106520c3410181fd0b9e054c0aa8239063e053413d82fb03de17740e882df038606ec0d981ab03460ae42eb80d301fa0444072810f025a02cc05b80bb017a032407680f301f204942ec81b10372070416b82dd039e075c0ef85d305e617941ce839b07320ddc1d0827d04f21494253848506fe08ac29d826b058a068415b82af04ca10942c745e58002002c00480150006003c0038013000a00441df83bd0782117c230845b08b2119c1da83b7079e10ac00f80370076010c023825304ae0974133815902b60a140ae816102ca0a4c0b5817302f6060c1248251061e0c4419485cf02a6055418f831b0ab209fc03d84f509c602342d8808309d6118c27385c9048a14942d5838907020dfc11584370bca129c2028409080e178c13e82af05620adc15481a1031a0a84162818504c209ac0be834b0a7605d41ea829b04be0da429445e58002002c001800f077e0edc1e780170046009c0ab803f0446173c0a98155047205342c283fd0b0608bc20c84030a4215dc2ae8589094a08cc126854d04e1175e000800b0012000c007800700260f0422f846108b610ac00b82670446173c0aa85df0ab2016404b80a500e60264053805b00e2023c04e85d70bb206c416885e1068e0d14137826b086e0b140d082b7055e178c2b4856d083e12ac132839304f9178e2e781550846129c132839304f91786000800b0006003c0038013000a00441df83bd0782117c22d8459076a0edc1e7842b003e00ac016804704a6095c12e826702b2056c142815d02c20594149816b02e605ec0c1830f06220ca42e7815302aa0c7c18d8525066e0e241c0837f04560cd42f08423080a10242038265055e0ac415b82a90342063415082c5030a0984135817d069614ec29b817507aa08dc29a829b06ae08ec29e825f06aa14a22f0c0170446173c0aa85710ad210dc2f0826e8baf035c08280e5021e032407980f701f2175a2f0c0010006003c0038013000a0efc1e0846108b6005c01080310086011c111825106220ca42e7815302aa0c6c2a5854707ee0db411f854504fa156c25483590bc2146c1a4835d045a14a22f0c001008e0ca41a7835f0a61177e0008009000a005c00f804704460c3c18883290b9e054c0aa831f073a0ddc1d183a104fa1494253838106fe08ac2b8853b095609ac2a582c304de0b440d845dd800e004c22e845f0baa078c0ec82e703c209d4176846d04ed176e0008009002a001c009800508ba118400b801f008e0a040228223061e0c44194830d0406173c0a98155063e17540f180b50246050c072812d0296034c06b80db01ba037c07080e3023605242ed84ef073a0e6c1bb83a30742177413d85c709aa135c236827505c60b9c0ef81d103ca0b7c0e185df0bb214940d88381045606e416881c105ba073c2e981ed05f207ec180820104fa0c2c25382170ae212ac2a5826e8bbf00040088157005e010c023828104a20c3c19485cf047205340518209014e0c2c04f820103f60be40f682f10ba609e40e7848505ba16e40e0823d037214ec0d882c304d517760008015000e004c22e845f006a010c023828104a20c4419485cf02aa17540f184df09c2125424b827504ee0b8c17381df03a20bac16f81ed038607cc2ee8093041202641858091040207ec17f81f504fa07bc25382ed0b82078412184ab05ca152c0e7826f05ba070416745dd8002001400b801f008e0a040228223061e0c44194830d0406173c0a98155063e176429281b1070208ac0dc82d103820b740e782e503c20bb40f781f503f60c04100827d0616129c10b85710956152c13745db80120054001800f000e004c1e0845d08be11841408045061a156402c80a500e6029c02f806900d602742ec81b10372070416e81cf03ae077c2e981ed0bae13dc24a849704fe09d413b830705ca07ec0f081f503de0bb22ebc007002611841408045061a080c0fe827b05f60be40f781fb0bae0c1c13f45d98002002c0038013000a004422d842b003e055c021804704ce094418783110b9e054c0aa8239063e05340d482c3034209ac15b8345055e149419b822b04ca108c21284210b1d175e000800b00120054001800f000e004c0028011077a0f0422e845f08b6119c1e7842b002e007c0158037007600f4021804704ce088c1248251061e0c4419485cf02a6055418f84f509c609dc2d882ed09ce13ac23181e10b92076412281d10b56149416f8437066e0e041bf822b038615ac2b481bb08a6111421181b30b6609940d5824b055e0adc0d082bf058a09a413585310a6e0d3411b85348bab001c009845f08c20a04022830d040607f40fb81f103d20bbc0f7827705f6125c13d45d3800e004c22e845f03ce0bac0f0827705ca11b413a45d18002002c0048015001e0ed41db84db09b215ca2e7c151029d) (ReplayFast.packedGroup 6 0x173c0aa8239029a17540f181db03a6179412d828d052a05b40ba817d030a063413982e105ba07140e781bd03ae06d40ef82c70ba6068c0f682b90ba2098c2b982a9016a0ac4072826501ae108c21284210b1d17460048015001e001c009801108ba117c230804305020114128830d040607f42e78155098a136426684c304f609dc17d82f903de0bcc18085dd05da09e413e81d103c2129c16f82e5038609d41688463096e12e41378437095616142df80ed021e04322efc0010016002400a8003001e001c0098011077e0ef41e0845b08b2119c1da83b7079e10ac129825704ba099c140815902b60a140ae81610b9e05542f2825b051a0a540b6817502fa06140c68193032e0ad40cf81a7035e01ac04a821300e60264185805300aa024410081fb03ea07bc2eb81cf0392070c0dd81b30356068c15c819b0bd2177c13982dd038206e416781b104de06a42ec84370342035c08282b701ca043c15780b5019203b413285d10ae6108c21284cd098616c4231849d0b09177e000800b002a000c007800700260efc1de83c108c2116c22c83b5076e0f3c215825304ae0974133815902b60a140ae81610bca096c146829502da05d40be8185031a113426582630a860aa4155819905460adc13081a1035206c40dc82d704e20d942a745e9800200cc0238311065209042a545db8002002c00480150006003c0038013000a00441df83bd0782117422f846108b611641da83b7079e10ac00b801f02ae010c006804704a6095c12e8267050205640ad828502ba0584022822304a20c3c1888329061a080c0fe85cf02a6055411c831f029a179412d828d052a05b40ba817d030a06342ed827b05f607bc2ee81d1039607140de81b50bc214941c0837f045617a404a821301320c2c048820103f60be42eb81ed039e07240e181bb036606ac0d182b90bbe07040e382dd039a09cc0ea84cf089a077413b826305d20bac15481eb05e2077c15882f704f20b8c13282ff090a09d4211842504fa163c2318491096e12e408281250272043c096813d01de03dc08881350b6615a42b885b7087e110c2ca45df8002002c001800f000e004c1df83bd08b611641da83b7079e10ac00b804704a6095c12e826702b2056c142815d02c2088c18883290b9e05542f2825b051a0a540b6817502fa06140c68193032e0ad40cf81a7035e06e416781b1035217640d08125056e04b4157811104ca108c2b484370a9609ba2f4c00100160054001800f000e004c00883bf077a0f0422d8459076a0edc1e7842b02ae010c023825304ae0974133828102b2056c142815d02c20114128830f06520c3410185cf047205342f2825b051a0a540b6817502fa06140c68193032e0ad40cf853b04d60b0c16381b1034606e415c81c10bd20aa413184c5098e113413982df05ba070c0e781bb03ae175c0d981df03f60c0416285d304020684179830b056e09e410b82af090a177c1328591022204b409245e98002002c00380130022116c215801702ae010c02382670502088c12883110652173c0aa8239029a066415882b704ca0684211842508420b142c781b3024a06ec169812d038604440e48569039e10dc2eb826f0a9607ec10b830b04011786000800b0006003c0038013077e0ef41e0845b08b20ed41db83cf0856094c12b825d04ce0a040ac815b050a05740b085e504b60a3414a816d02ea05f40c2818d0326065c15a819f00be028c1048073014e0c2c027809f040207ec2eb81cf0392070c0dd81b30bce09ac16182c5036206840dc82b70382066416e82a904e6113413145e78002000c007800700260ef41e0845f08b600ac023830f065214e429d8237068614d22edc0010016002400a8003001e001c00983bf077a0f0422d8459076a0edc1e7842b04a6095c12e826702b2056c142815d02c2179412d828d052a05b40ba817d030a06340c98197056a067c0d381af036e06fc26d84d90ba209cc16d85db03991796000800b0012000c007800700260efc1de83c108be118422d8459076a0edc1e7842b0056011c129825704ba099c140815902b60a140ae816102ca0a4c0b5817302f6060c0c5830f06520f14206844b04c609cc1538197056a067c0d381af0bca017c051820900e6029c185804f00b2027c100855903f60ddc1d081f503de175c0e782dd038206e40d882c304d614e429d8237068614d22f2c001001600240038013000a116c2158017003e011c1338223061e0c4419485cf02a6055418f85e503ea07bc2eb81cf05ba07040dc82cf036206a416185d9034209ac09282b7068a04b4157852502220cdc1c0837f045609942118569086e09bc2f383a30742152c29d8091013202522f3c0010012000c0078007002600141e0845f08c2010c0238251061e0c4419485cf02a6156402c807300d601b4038853b0a960d841b6855a8baf001c009845d08be11840eb81df0ba607b417c827b092a125c13a827705ca0bb40f045e58002002c00480150006003c00380130782117c230845b0856099c1408045061a080c0fe81fb06020804183830b041608441098215042e08642f2827b0bae0bec0f681ef03ce17740f081d105be070c0dd81b30356068c15c85e70ab209fc02c8097014a13d40398099014e09dc02d8071011e027417581df03ae073c16e81c103720b3c0d882c30bb2)) (q (ReplayFast.packedGroup 5 0x1cc02f85e504d60d14292833707120dfc19a85e68bcb00040058003001e001c00983bf077a0f0422d8459076a0edc1e7842b04a6095c12e8267050205640ad828502ba0584022830d0bca096c146829502da05d40be8185031a064c0cb82b5033e176c2ef81ef0bba09fc18381fb0bae073c0e481c3037606cc16182c5036206840dc82b70382066416e82a904e6113413145e780020024001800f000e004c0028011077a0f0422f846108b6005c010802b005a010c023822304a20c3c19485cf02a60c6c2ed855900b201ec0528073011a029c02d806300d601c4044809d0bce14dc1ea8361046e14d42ad8357047614f41aa8353069a146c1b3822d0a511776000800b00120054001800f000e004c00283bf077a0f0422f846108b611641da83b7079e10ac00f804704a6095c12e826702b2056c142815d02c20c3c18885cf02a60c7c2f2825b051a0a540b6817502fa06140c68193032e0ad40cf85db0ab20164039805f0bbe07bc2ee81d109e613c4139857304c60b7c05a82a9038603940cc81bb01ae0adc0d985d903420b140d8826b03720d140e0852505ba0cdc11585e3039d177e0048015000e004c2308281008a0c3410181fd0bb607d417d81fb04f60c1c27b827e8bc7000400580070026004422d842b02ae010c1338281008a094418682030b9e055411c814d0bb617742eb81d103f60c0416f8307038609fc0dd84e3036606ac0d182b9056209942f184210b1d176e004801d05020e741cd839906ee0e8c1d085db080210e411485df0412178418581ef040207ec0fa45df8002002c001800f000e004c00283bf077a0f0422d8459076a0edc1e7842b003e011c129825704ba099c140815902b60a140ae8161061e0c4419485cf02a60c7c2f2825b051a0a540b6817502fa06140c68193032e0ad40cf852507120e041bf822b0bbe14ec13582c3036206e40e085d50bd2085c185820103f607d40f785d7039e072416e81c304e606ec22681b304c60b1415481a1056e06622eac0010016002400a8003001e001c0098011077e0ef4230845b08b20ed41db83cf0856005c0ab804304a6095c12e8267050205640ad828502ba0584022822304a20c3410181fd0b9e055411c814d0bca096c146829502da05d40be8185031a175426d844d04f6098c17d82a903de06642ee82b703a206840e582c5038a06cc0de81bb05a606d40e1826f058e072421b81a3039e0ae42eb82b10602099413e85e3084a10842c784ab024a15bc09681108bab00040058003001e001c0098011077e0ef41e0845b08b20ed41db83cf0856055c021825304ae0974133815902b60a140ae816104a2) (ReplayFast.packedGroup 1 0x80090006003c0038013000a0f0422f8461008e0c3c18885cf02a60c7c2ed855900b2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x4000000000001000000000001200408240000082000000000400800061004240 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000000001200408240000082000000000400800061004240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x2ac100851d0a7607ec11d826b0ba215041a683550466146c1168529063a178c0e781d703be17940f682f90ba609ec0f085e08bcb001c009845f03ce0bac0f085db04ed178e000800b0006003c003801306260efc1e0845b08b20ed41db83cf0856094c12b825d04ce05640ad828502ba05840e481c3037606cc16281a1056e06642f18263089a1034139825b05ba0a340e08295037205b40d88175058605f40cf8185056a06340cb81928bc700040058003001e001c009801106260efc22c83b5076e0f3c00b81570086094c12b825d02b2056c142815d02c20594149816b02e605ec0c1818b044609442e781550472053415382a9055e0a841328261084a10842148401080616442ae80d701ca02ca2f0c0010016002400a8003001e001c0098313077e0f0422e845b08b20ed41db83cf0856094c12b825d04ce05640ad828502ba05840b2829302d605cc0bd81830316136c26c849504e6098c13a82a705ca065c0e782b505ba067c0e082c3037206c22efc0010012000c0078007002600141e0845f08c2055c023830f0b9e054c11c831f063605341f083df00be028c03980a700b2026c2ac83a10a551766003801308c209ec2ec82f903d91776001800f000e004c1e0845d08be118413985cd05ba12540e782e504e9176e000800b00120054001800f000e004c18983bf0782117422d8459076a0edc1e7842b04a6095c12e826702b2056c142815d02c20594149816b02e605ec0c1818b099e1334236827304c609d415382e5032e073c15a82dd033e070416181b903611766000800b0006003c003801306260efc1e0845f08b611641da83b7079e10ac129825704ba099c0ac815b050a05740b0827705d6077c0eb81cf0392070c0dd81b3058a068415b81990bb21134206827304b60b7414681c1052a06e40b681b102ea0b0c0be819f030a0ad40c6819703251766000800b0006003c003801306260efc1e0845f08c211641da83b7079e094c12b825d02b2056c142815d02c2098c2e682a90896063412d8185051a05f414a817502d9175e000800b00120054001800f000e004c18983bf0782117c230845b08b20ed41db83cf0856094c12b825d04ce05640ad828502ba05840b2829302d605cc0bd8183031613dc27a84f309e209ec13b827304c60be415381ed032e0bac15a81df033e075c16181cf03620b740e081b88bab002400a80070026117c2308281008a0c3410181fd03ce07b42e981fb060e09fc27b84f504f609dc17d81ef05d9174e003801308be11840fa82f903de09ec176849704ed17460008003001e001c00983130782117c22d802b046e14ca2e7c151029d) (ReplayFast.packedGroup 4 0x117c230802102ae011c2e7815304720c6c0a683e107ba17442ac805900e6018c1b4822d06ce14a22eec00100160024001800f000e004c00280110782117c2308467076a0edc1e7842b002e055c01d8043008e088c1248251061e173c0a9815504720c7c18d814d07c20f7c2e8855900b201cc032852b08de178421184210b1e035c082812501ca043c09680b5019203cc07c81110ae616c41e284eb0ad2172421b85aa8bc300040058009002a000c0078007002600140088313077e0f0422f846108b611641da83b7079e10ac00b801f02ae010c023825304ae0974133815902b60a140ae816102ca0a4c0b5817302f6060c0c5822304a20c3c18883290b9e054c0aa8239063e0c6c0a683e107be177c2e885590baa01640f0807300ca01b4038852b09ee136c26c84970bc21774131826b03820a9c1a283610372065c29281b1056a0cdc1c0822b0352067c2ad81a1034e0adc0d782af059e099421184250842163c06b812501ca04b405a81110ae60f142b4843704de0db42a545d1800200240018007002600141898461002e007c010802702ae00b4023828104460c3c18883290b9e054c11c831f063605341f083df07ba0f8c2ef839906ee0e84292852b07120dfc115833500ca01dc056820d00e60234058830b0092013c028807d010e)) (q (ReplayFast.packedGroup 3 0xc7c18d814d07c20f7c2e885590baa01640f0807303b2019403781d10a5611bc2f085df04d615542ed8397071a09cc2e682df09c6175c0e18301037609f40d984a709da0b140d082b703320abc1548265031a10840c2817d02ea05b414a828d04b6107c2c785dd020a091408780f90b91177e00080090006003c0038013000a0c4c1e0845f08c2005c01481570086011c1118251061e0c4419485cf02a608e418f831b029a0f841ef85df0ba2156402c807b00e6023402d806500d201ac038807f0a560d141b08525066e0e041bf83350ab614dc28e83310bc6146c1b582350a61178e0048003001e001c00980050782) (q (ReplayFast.packedGroup 2 0x13c413185cf054d17461408045061a17442ea81e10bc2177c13585db04fe176418381fa8b9f000400580090006003c0038013000a004418983bf0782117422f846108b611641da83b7079e10ac0ab80370086011c129825704ba099c140815902b60a140ae8161008a0944187830d0406173c0a981550472) (ReplayFast.packedGroup 1 0x800b00120054001800f000e004c18983bf08b20ed41db83cf04a6095c12e815902b60a140ae816102ca0a4c0b5817302f6060c0c585d109e6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4000000000001000000000001200408240000082000000000400800061008240 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000000001200408240000082000000000400800061008240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0xf9c12d828d052a05b40ba817d030a06340c98197056a067c2e8818f030e05fc0bb816f052e0a3c0b1815f050e0a0c12a8335062e175403980590ab213bc1bb85d30a4a07ec03a81f5011a07bc04081e90a3e078c19f833b0bb609b413581d10586072c16581c5037606f40e182cd05be0b1413981a1089a0adc131819905511756000800b0006003c0038013000a0efc1de8459076a0edc1e78157008e094c12b825d02b20c3c18885cf02a608e418f814d07ca0f9c12d85d1031e061c0bf817702de0a5c147816302be0a1c1418255066a0c5c02e805f0a3e0e1c29245d38002002c001800f000e004c00283bf077a11641da83b7079e055c023825304ae09741408159008a0c3c188830d0b9e054c11c831f029a0f941f3825b0ba2063c0c3817f02ee05bc14b828f02c6057c143828304aa0cd41008307061609fc10483770a491746000800b00120054001800f000e004c1e0845f08c2116c2158157008e099c1408045061e0ca4186820303fa173c11c814d085e06540cc82b7034206a40d881b9038217442e981cf03ae077c2ea82730bb209ec17d81ef03d2078c0ed81d305c207140de81b50bae09ac2ed81d105be070c0dd81b3059606ac13681a306860ae40cd82ab04c613c4266827705d607b417c81fb04020c1c185827f04260e8429d45db800e004c22e845f03b20b9c0f0827505da11b413b45d98002002c0048015000e004c22e845f08b610ac1338281008a0c3410181fd03ee07c426c8495092e098c13a827705560bbc0cd81e305720b9c0d181d103560b7c0d981c30375175e000800b00120054003801308be116c2158267058a0b1c0d981a303760ae40e1819b05be0aac0e8826303b213340f082ed04ed1756000800b00120054001800f000e004c002845f08c2116c215804704ce0a04022830f06220ca4186820303fa173c0a9831f09e6136c267844d04f609dc13182fb05d60aac0f781ed03360bb417c82b903c207ec0d181d904020c1c0e8830b04fe072c10482130742071429281bd06fe06d429d82c704d5174e000800b0006003c00380130782116c215826703920b740e18273037611340d9826303560aac0d182b90335174600480150006003c0038013077a0f0422f846108b6055c2e78239029a10bc1bb838b070e0d142ac826b00f60294162808d014e06cc044809d0376070c2e881e103b207440e582df038a09cc0de84c9059a14cc13683570a7d17460048015000e004c22f846105020114186820303fa079c0f685d103f60c1c13f84f709ea09ec13b82fb03de0bb22e8c0070026117c23081f505f207bc13d82ed092e09da2e7c151029d) (q (ReplayFast.packedGroup 1 0x141df83bd0782117c230845b08b20ed41db83cf0856055c023825304ae0974133815902b60a140ae8161061e0c442e7815304720c7c0a6842f07ca) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x4000000000001000000000001000808240000082000000000400800060004200 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000000001000808240000082000000000400800060004200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190449)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x800000000000000000000000000000008000 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x11b423182770bbe097c14e817702fe061c0c782ab03360ae40d181ab036606ec0e182df04e60dcc1b785e28bbf0054001800f0022102c224801702ae088c2e781550472053420383e90af2035407280cf0b8e13ac27385de8bc700040238281061e0ca42e881d1039607140de81b503560b1c0d9826b03760cec0e185370392084c0e7830b03ae08040ef81fb05d60be40f645df801e004400b81570086088c12885cf02a6055411c83f9082605342ed840707d215e40808131021e04f407680f9026e16142e483fd08a2177c20085688bb300040058009002a000c00780070026117c22d8459076a0edc1e7842b078e102c224804704b60974131826705020ec41d9830f0652094c12b815902b60a140ae8161051a0a540b6817502fa06140c682a903320adc0d081a9036206e40e081c7039a176c2eb81e105c60b940ef81cf03ca072416e81eb038609cc17b81bb06e60dbc0fc81b3058a09ac19d853704260c2c100830503f609fc17c84f503da0bac13b45dd8002002c0048003001e001c009845b0856102c00f804704c6099c1d883b3061e0ca42e881d1039607140de81b50bb617742ec837d070a0dfc11581770a4e05fc0308085030e01cc046818f009601e4155852303360dbc15c853703460b1c13545e18002002c00480150006003c003801308ba117c22d8459076a0edc1e7842b078e102c224804704b60974131826705020ec41d9830f0652094c12b815902b60a140ae8161051a0a540b6817502fa06140c682a903320adc0d081a9036206e40e081c7039a176c2eb81e109ee125424b827f04ea09dc17182e503be073c17581c905ba07b40e1827303e606ec1b9836f03f206cc18282c5061609ac109853706fe0cec2ee45db8002002c00480150006003c003801308be116c22c83b5076e0f3c21583c708161124015804704b60974131826707620ecc187832904a6095c0ac815b050a05740b0828d052a05b40ba817d030a06341548199056e06842e881d109760e841cf82730a460b7c02580a1038601cc05381bb00d602740d982c504d614ec29c8343046e14d22e8c0070026117422f846105020114186820303fa07dc0f881d903c217440f782fb04f6125424b827504ee0b9c17781e28ba3001c009845d08be07a417681e304ee0b9c23682748bbb000400580090006003c00380130022117422f846108b610ac205844902ae00bc023826304ce0a04022830f06520c342e78155047205342eb81e103b207440e581c5037a06d40d681a5057606741568191031206040bc85dd0bb205dc0bf8187031e0aac0cd82b9034606ac16381b3059a09ac0dd81c303920b7c0e7827303ae0b941b9836f03be09d4236849508c6175413b827b05d607b417c81fb04020c1c185827f042613ac273853706b608f41a1827904da124c2e885da8bb300040058003001e001c009801108b20ed41db83cf078e005c0ab804704b6097411183b10766094c12b815902b60a140ae8161051a0a542e78155047205340b7829d052e097c14783fb080e0fa40b1857902be044c143812d0506048412a83d707920f942b045db8012000c0078449005e00ec0218281008a0924128830d0406072416f81cf04e6075c1b9837503be1754175827903da176c2ec82f90b7608f40fd8301096e080413e830b072a086c2a845df8002002c001800f00220edc1e7840b002e088c2e7815507f2104c203857901aa0404072810f017603b42c185848bbb00040058003001e001c009801108b20ed41db83cf078e055c023825b04ba0ec41d9825304ae05642e78239029a0fd41f9825f04aa0a7c1418297050e0a3c0b1815e8bb700040058003001e001c009801108b20ed41db83cf078e005c0ab8043008e096c12e822304a20ec41d9825304ae05642e781550472104c0a6810b02520514087812d029603ac07c8113027e15fc2e483ed07d611442b0825505060a1c0af8163051e0a5c14f825f080e12342be45d98002002c001800f000e004c008845908ce0ed41db83cf08560f1c00b81570086011c12d825d044609441d883b304a6095c0ac85cf02aa08e4209814d0b72037c0858129028a0394087812d0296032407580f9022604fc2d885c908c611442bf856507da0954141828702be058c1478297053e097c203848d0af9175e0f381ed00120054003801308be11841408045061a175c13d84f7092e09fc13b830705da07ec0fa81ee8baf002400a80070026117c1408045061a080c0fe82f905f607ec0f7830705da09fc27a82768ba300040058003001e001c00980050022117422d8459076a0edc1e7842b078e102c021804704b60974131826704a20ec41d9825304ae05641eb844f07e20954141828702be058c147829702de05dc0bf8187031e0aac0cd82b9034606ac0d981bb038607240e781d703be174c2dc82790baa09d417281e10ba2079a2eac0070026117c2308281008a0c3410181fd08da125413b827b05d60bec17945d3802a000c00780070026004422e840b0892010c140804504a20c342e781550826037c08580e5021e033c07c85c904fe0c1c0fd81f503de174c0f082e504ea11b424a85c68ba7001c009845f08c2079c17681ed04ee0be424b827a8ba3001c009845f08c20a04022830d040607f40fb82f305ea0bec176827b092e09da2e7c151029d) (ReplayFast.packedGroup 5 0x56c142815d02c20a3414a816d02ea05f40c2818d0552066415b81a1035206c40dc81c1038e07340ea81dd0b9e08e40a685db0bae07842ef837306de13dc27a827b04ee0bec17481eb05ee176413a85b105c60b9406481df039e039417581c901be07b417981c305f206ec0fd81b305960804162830b04d6084c29c853708de0d8411e834304f209b424985b88bb3000400580090006003c00380130022116c22c83b5076e0f3c21583c70816005c0ab804704b60974131826704460ec41d9825304ae05640ad828502ba0584146829502da05d40be8185031a0aa40cc82b7034206a40d885cf02aa08e4209814d0bbe0dcc1b7846309d6139c2ec81c303760b440d982cb03560b140d182bf04d60ae4134819b0556063c0c3817f02ee05bc14b828f02c6057c143828304aa0f5c1e483e50bba158406880fb01ca043c06180c501d6174c23e857e8bbf000400580090006001c009845f08c2011c1d883b30bb6148c2ac80a9016202ba2e9c0010016000c00783b508561124023830f065216742e985368bbb000400580090006011c14083b1076601ac04a821300e60264185804b0122080429182ff06e217722e9c02f047a0d0c13684310b3d1766000800b0012000c00780070026001422d8459076a0edc1e7842b078e102c2248017005e010c023825b04ba098c1338281008a088c12883b107660c3c194830d04a6095c101815902b60a140ae8161051a0a540b6817502fa06140c682a903320adc0d085d103a2176c0e482df039e09cc0eb837306e20dbc0ef85d505d607b417c81fb060208041858213042e17640d582c503460afc13582b904d214e429b819b06c208f41558279031e123c0c385b702fe05142e9817702961144227816f027e0a5c2b2828f04aa058c141815f050d1766000800b0006003c0038013000a116c22c83b5076e0f3c21583c70816055c021804704b60974131826704a20ec41d9830f06220ca4129825702b2173c11c814d0ba207440e581c5037a06d40d685db03660b3416985dd04aa0a0c143815f02c60a3c14b816f02ee05fc0c3818f0556066c15c81a305820b1c134826b0a7214dc1b08383068609e4136848f092616ec2e984e50a8e09ba2eec0010022005c0ab8035008e088c18883290b9e054c0aa823907f2104c0a683d707920f942b080fb0242043c09680e9022215d4272826f0a92151c1b6824304fa129c2b745e18002002c0048003001e001c009801108ba117c230845b08b20ed41db83cf08560f1c2058449008e096c12e826304ce0ec41d9825304ae05640ad828502ba058414682950b9e05542e881d10bc209ec2ee85d904ea)) (q (ReplayFast.packedGroup 4 0x97c147831502c609540af828705051746000800b000e004c008845d08b610ac0ab82670b9e08e40a685d103a2072c0e281bd036a06b40d282bb0bb6175c0f085e1084212140cd82b3057209940d1838d035609e40d981bb038607240e781d705ca077c2ea82748bc3001c009800508ba117c23080470502011418685db0bae07842f0834906320cb418a85d904fe0c1c0fd85df0392073c0eb82e503be09d4236849504ee09ec17582f903d9177e000800b0012000c007800700260014008845b08b20ed41db83cf08560f1c2058449002e00740ab803b008e096c12e826304ce088c12483b10766094c12b815902b60a140ae8161051a0a540b6817502fa06140c682a903320adc0d081a9036206e42e7815302aa08e41fc8413029a177c1b981c305ae06ec0d981ab03460afc15c826903360ac4155818f0546061c0bf817702de0a5c147816302be0a1c141825507ae0f241f2856101f60484087812d01d203cc08885750b5a11142b5856f080210e41148423080a0984138826506ca0df419283270a5e14b4033807300991766000800b00120054001800f000e004c002801108ba117c230845b08b2119c1da83b7079e10ac1e3840b02ae00bc021804704b6097413182670502011412883b107660c3c194830d04a6095c101815903fa) (q (ReplayFast.packedGroup 1 0x102c0ab804704b6097413183b10766094c12b815902b60a140ae8161051a0a542e78239029a17841fa83f30ba20aac0c7818702fe05dc0b7829d052e) (ReplayFast.packedGroup 0 0x40058003001e001c009801108b20ed41db83cf078e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x4000000000001000000000002200008240000082000000000400800051000200 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000000002200008240000082000000000400800051000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183c3001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x2000000000000000000000000000000020000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xc1c25c84b7040e0824292822b0b1e0414092810f025a03bc07b811f0b6616fc25584a90b29174e000800b00120054001800f000e004c002801108ba118422d8459097e12f41d683a9074e0e941da83b7079e10ac00b81570076010c023825d04be099c0228223049209441d883b3061e0c44110825304ae05640ad828502ba05840b28293053605d40be8185031a17540a98155047205342eb827b04e6174c27a84cd08da09fc131827506120aa40fe819905f60adc0f781a103d206a40f181b105ce06e40e881c105be0b740e181cf03760b940d981e103560b140f381a304d607b417982b905f209e40cd82b103f60c0424282ab04ca0c1c13e818f084610941038187041205fc0bb829d052a059c14681630512096c0af83c5078e0f9c20f8427050e09642c78283063e0d1429280d7024a04e419a80e5025a04f412a80b7018e044409785770ae2159c25684890b5d174e000800b00120054001800f000e004c008845f08c2116c22c83a9074a0ed41db83cf0856055c023825d04be099c02283b1076608841298257040a05640ad828502ba05840b28293053605d40be8185031a174c0f885d502aa08e40a685d704f609dc17781e303b6074c17081c5037a06d40d681a5057606742ec84f109c6098c15482ad032206240c08179053e0a5c2ed83c5078e0f9c2ee8423094e099413e82b106060ae417d81a303de06ac17681b303c206ec0ec81c303a20b7a2eec001001600240038013000a004422e846108b611641d683a9074e0e941da83b7079e10ac00b801f02ae00ec021804704ba097c13380450446092412883b107660c3c188822104a6095c102815902b60a140ae85d30baa054c0aa8239029a175c13d85dd04ca0ac415982b90556068c0c781ab058e061c0d9826b02fe06ec0bb81c3053a0b7c14a81d102ce076417381630512078413a815f04b20bb423184e709d60a1c18f834503de0bd414182fb04f207f41818485040609f410384b704121494115833504aa177c25584ad0952178408780fb01fe042408585670b76122424085af0aed1786000800b000e004c22e842b001a011c19480ef01ee16542d945df8752005c021822304a216fc2b88147029605022eec0010016002400a80070026004423384bf074a0f3c215801702ae00dc01d80430446092412885d502aa08e40a685d70842107c2c780d7020a0494072810f025a032407980f9022216c42b484e709d610dc2e482450b55176e000800b00120054003801300221174230845b08b212fc1d483a7074a0ed41db83cf0856005c0ab8043001a011c12e825f04ce0114111825107620ecc194822104a6095c102815902b60a140ae81610ba617540aa8239029a175c13d825b051a0a3c14a8289053a05dc0bf8187031e0aac0cd82b3057209940d18423084206ac16381b304d606ec0e182df03a2076417381e104ea0bb423184e709d607bc17a82fb04f207f4181820304fa081c25b82090bb610741fc858f020a049409c810f025a04f407780f701f2044409a85b30b9215bc2db843f08a616522edc0010016003c00283a5076a0edc00f8043008e094418783110baa054c12c8573063e0d1429280b50456039406b858e8bb300040058009002a000c00780070026004422e846108b6116423384bf07520e9c1d283b5076e0f3c215815700860034023825d04be099c022825107620ecc18783290442094c12b815902b60a140ae81610baa055411c814d0bae09ec13f830903fa0bec0f782ed03c207640e882df038606ec0d981ab03460ae40cd85d904b60a3414a829d02ee05fc0c3818f032a0aac0cc82b104c60adc13284c5098e102c26184c10342108c21085930352035c082813903620394087813d0372032407380eb01da03bc07b8135038216c416e8463039e075c0ef82eb03da0bcc17c82790602124413e857f097212dc2af85850b6e16cc21b84870b291766000800b002a000c00780070026004422c83a5076a0edc1e781570086011c12e825f04a20ec41d9825304ae05640ad828502ba05840b28293053605d40be8185031a17540aa8239029a175c20682630b8e0aa406782b101ca099406b8423084a108421385928baf00040058009002a000c007800700260014008845d08be116c22c84bf097a0eb41d483a7074a0ed41db83cf0856005c0ab803b0086011c12e825f04ce0114111824904a20ec41d9830f06220884129825702b2056c142815d02c20594149829b02ea05f40c2818d0ba607c42ea815302aa08e40a684f709b6136424a849704fe09cc131827504ee0c2415482ef0332078c15b82e7034207440d482df0362070c0dc81bb038206cc16e81ab058a073c0d1826b05ca0ae40f0819b05620bb4155826503de0bd40c78423084a10840fa8279030e07ec180817f060e09f40bb8207053a082414a8167051a058c144825b02be0f141e3841f07ce109c14382590b1e0a0c1a2831f01ae049409c852501ca04b409e8335016e031c088812f04aa15dc2b88567095a12242d745d582a2053a2e9c009002a001c0098461097e0114110820503fe07dc17e81fd04f60c2427b827e8ba3002400a80070026117c23084bf008a088427984db099e09fc13d827706120bb40fe82fb03dd173e0048015000e004c23084bf008a088427984db04fe09ec184830105f1) (ReplayFast.packedGroup 3 0x40058009002a000c007800700260014008845d08be118422d8459097e0ea41d383a5076a0edc1e7842b003e055c021800d008e097412f8267008a09441d883b3061e0c44194822104a6095c0ac815b050a05740b085d502a6055411c814d0bae09ec2e984f3099e1124225844d0ba209fc13b825b04c60784184828d03b207f414a81d105f60a740e58177038a05fc0de8187036a063c0d682ab034a066c15d82b9033a0acc0d182ad04ca06ac16381910846109421081b304d606240dd8181038605e40e4829f039e0a5c0eb82e5051e077c13a828905d6118c12c81ed05e60c7c1a282f90b9e09e40fd827d0922))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x4000000000001000000001000200008280000082000000000400810041000200 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000001000200008280000082000000000400810041000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x88c124825107620ecc196825304ae0564141828702be058c2e98155047205340ec82e503a209d416f84e709d6070c0dd81b303560b140d182bf04d60ae4134819b05620aac132818f084610840c3817f02ee05bc14b8169051e0a2c12d83c5078e107c12c858f068a0414092810f025a03cc07c81110b9215c422285aa8bb300040058009002a003c00380130022117422f846108b6116425f83a9074e0e941da83b7079e10ac0ab8043008e095412e8267008a09441d883b3065a0884129825702b20a0c143815f02c6174c0aa8239029a175413d827f061207f417d81ef03d2078c2ec825b051e0a5c0b7817702fe061c0c7819503320adc0d081a9036206e40e082dd039e075c0ef85db04ee175c17682eb098a131c0f081ed05e6076417282f904f2074413a8301090a0b7c13e81c3094e12dc25c81bb036606ac0d182bf057209a415884a904ca16fc2c9811f025a04922edc0010016002400a80070026117422d842b04ce1334236826304ea0aac173819b03a20ae416f81a3038606ac0dd81b28bb3000400580150006003c003801300221174230845b08b20ea41d383a5076a0edc1e7842b02ae010c023825504ba099c12883b107660cb4129825702b20a0c143815f02c6059c14a816d02ea05f40c2818d0ba6055411c814d0baa09ec20682630552066415b81a1035206c40dc81c105ba073c0eb81df0bae135426b846d04ea0b9c17281d103c20b7c0f381c303da0bcc0dd82f904f206cc1808485035609f40d182bf094e0ae413482b1096a09942dd8425083e04d42c7813d0271175e000800b002a001c009801108ba117c23083a9074e10ac021800d008e094419485d302aa175413d82770b8e0bb417580cf03c207b417980e505ca0be413c80d901ba038413a83010922118c13e84a7096e12e42df85b3095612a42ca45d58002002c0048015000e004c008845d08be116c22c84bf097a0ea41d283b5076e0f3c21581570086011c12a825d04ce011412883b107660cb4110825304ae0564141828702be058c0b3829502da05d40be8185031a17440f885d302aa08e40a684df09c213dc26d84d9092a125c13f827304c609d413b830905520bbc0cc81e3056e0b9c0d081d103520b7c0d881c3037206ec0e081b305ba06ac0e781a3057e0b9415c826903c2066c15882ed055609940f7818f0846109421081f5030e0c040bf827d02ee12a42e0816f023e0a5c096828f024a096c20f858e8ba705440a745d180120054003801308c212fc0228221040a07fc0fb82fd03fa09ec18484f704fd173e0048015000e004c23084bf008a088427984db04fe09ec184830105f1) (ReplayFast.packedGroup 4 0x2400a80070026004422e845f08c2116c22c8467097a0ea41d383b5076e0f3c21581570086011c12a825d04ce011412883b107660cb4110825304ae08140ac8283050e057c0b18167052a05b40ba817d030a06342e881f10ba6055411c814d0baa09ec13985d909ea13c4271827704c60bbc15481e30332076c15b81d303420b840d481c5036206f40dc81b5038206b416e81cf0bb6078417681ef05ea0bec13c8303090a13a413e84a709da175c13a85b105ce03240e880e505be03840e181bb036606ac15f8269095212d42df45d78002002c0048015001e001c009801108ba116c25f83a9074e10ac0ab80370076010c02382670492094419685d302aa08e40a68463096e175c15c82c104d212a42df810d023e043c09680eb01e603dc07c81290b6617242dd8465048a11f42d5844f0afd175e000800b00120054001800f000e004c22e8459097e0e941da83b7079e005c01b803b0086011c12a825d0446092412883b10766094c12b815905060a1c0af816303360ac41558265031e061c0bf817702de0a5c147825b078a0f1c20f858f020a0494087812d01e603dc07c81110b6617242b88453048a16aa2edc0010016002400a8003001e001c009801108ba116c22c84bf074a0ed41db83cf0856005c0ab803b0086011c12a825d04ce)) (q (ReplayFast.packedGroup 3 0xea41d383a5076a0edc1e7842b003e055c021804704aa0974133804504a20ec41d9830f06220cb4110825304ae0564141828702be058c2e9815302aa08e40a685d504f6174427984cf0892112c226827f04ee096c1318309051e07f414b82fb02de07bc0bb82ed02fe07840c381d9031e074415581cb0336071415c81bd034606d40d582c7035a06cc13581a5058206ec15d82690386067415981c9055a09940e781910846109421081d705ca06240ef827503020bac0bc81ed05e605c417c85cf04f20a640fd827d091e0a4418384a909720a2c10385bf04b2082408f831f068a1494096822b024a163a2e8c0010016) (ReplayFast.packedGroup 0 0x40058009002a000c007800700260014008845d08be118422d8459097e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x4000000000001000000000000201008280000082000000000400820041010200 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000000000201008280000082000000000400820041010200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x315008d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x8000000000000000000000020000020200 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000020000020200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xc00780070026004422e845f08c2116c22c84bf07520e9c1d283b5076e0f3c215801f008e0974133804507620ecc196822104a6095c0ac815b050a05740b085d702aa176c13f830903fa08ac20d83cd0792099412d828d052a05b40ba817d030a06340c982af056e06840d481b1037207042f184db099e113413d827704c60bec15481ef05620bb415c81e1034607640d581d10366072c0dd81c5038606f40e481b5039e06b40eb82e50582077c13a826905d607b417985cf04f209f424884a7097217522f1c009002a001c009801108ba117c23084bf097a0e9c02282210ba207c42ed827f061207f413982dd039e075c0ef85e304ee0bbc17585e103c6177c13a8495092209ec13c82fb05e5178e000800b00120054003801308ba118422d84bf0856099c02282210bb609fc18481fd099a125c236826304f609d415482fb056207bc15c81e90346078c0d582e7036607440dd82df038517860048015000e004c22e8461097e0ea40238045065a08842e881f10bae05542ed827f061207f417782eb03c607b42ef8275092a09ec17d82f903de0c04176827d03c2129c25c81d90baa074413482df057e070c0d581bb0365177e000800b001200540038013000a118425f84bd076a0edc023804507620ecc18783110442175c0a985db04fe0c240fe82e505ce07840e882ed05be07bc0e181f505f606ec0fd827b03660c1c26c82c5040e172c1358209063e0d1429245d58012005400380130022118425f83a9074e055c021804504a208842eb8239029a0fcc2ed827f061207f424a827b05f60be4179830104f209f424784870bb216dc08f812d0251176e000800b00120054007800700260014008845d08be118422d845908ce12fc25e83a7074a0ed41db83cf0856007c01b803b0086011c12e8267049209441d883b3061e0c44196825304ae05640ad828502ba05840b2829302d605cc0bd8183031617440f885d702a6055427b84f509e613c4271827b04ee09cc13182ef054e078c0ed81d305c207140de81b5035a176c115841b079a0f24132825b0b9615cc157828d063e02d409182b7052a039409681a102da036c06e80e3023606a40ba85b1036205f427384eb08c606e40c285c90382063412285ab05ba0aa429281cf056208240eb82b9040e077c160820305d609a40fe846505f616cc179848f04f1176e000800b0012005400380130022116c22c8467097e0e941da83b7079e10ac1dd8157006e00ec021804704ba099c124825107620ecc129825702b2056c142815d02c2175c0aa8239029a0f941f985db05f6175415b8199055e0aa4132818d084606142c7817d01ae0414092813902ea0394087812d027a05b406480f301f2044409782950b62158414684e709d60f5c12d85c9078a09142d584370ad1175600881570bae08e40a683e507e606840d481b10372070416e81cf03ae175417581de8bb70004005800700260014008845d08b611641d483a7074a0ed41db83cf08560eec0ab8043008e0974133804504a20ec41d9832d0442094c12b820502b2056c142815d02c217442eb8155047205341f283f303fa0c0c101827d040e129c27682090432176c2b0856707ae0f6423885df03460ae42f0858f04ca0abc15882b70552068415f818d035209a40c281b10952121c0be81b904f205d40e082f502da0b741768295039e078414682e504b609d41e285d90ae2051c0a581408bc300040058009002a003c25f83b5076e0eec01b803b0086092412880d7020a0494072810f025a02d407980f9022215cc2e483c5048a16ac25585708bbf00040058009002a001c009800508ba12f41d783ad074e0ed41db801d008e0ec41d9830f062217442eb815303560b1c0d982cd04d606ec0e182d905be07440ec82e703c209d417682f504f212dc244848704da177c1e284390452172c138831f068a14941a883810a99177e0048015097e0ea41dd80370076010c12482510bba04b4093812b0b9209142d584ab0ae216fc0a0814b028d1776000800b000e004c22e842b0776003402383290222045408e85710b6612ac2ca45db8002002c00480150006003c00380130022116c22c8467097e0ea41d383a5076a0edc1e7842b02ae00dc01d8043008e0974133824904a20ec41d9832d04a6095c0ac815b050a05740b085d10bae08e40a683f301a203ec090812f01ca043c096813d019203cc07c811f027216c42c784e704ca17241578245056e176413482bf058206ac15c81b3056206ec15481c3031a0b7c0c281d102fa07640ba81e102da0bb414a82f5051a09e412d84b7078e16fc25585aa8bb30ea40218251096212a42df45d782a2053a2eac0070026004422e83a70776010c0238251065a07bc17982ed04f2078427481d905ca074413a82df038606ec0d981ab057e09a4243848f0ace16dc09f814b0289174e0048015000e004c008845d08be12fc1d483a70776010c023804504a20cb411085d103e2137c27084f7092a125c13f827504ee0c2417282ef03c2078c17682e703de0bd40e881f504f20b7c1808483038609f40dd81b303560afc1348487095212d42b385c5024204b408f45d180120054003801308c212fc0228221040a07fc0fb82fd03fa09ec18484f704fd173e0048015000e004c23084bf008a088427984db04fe09ec184830105f1) (ReplayFast.packedGroup 6 0x12f41d683a9074a0ed41db83cf08560eec0ab803b0086011c12e8267008a092412883b107660884129825702b2056c142815d02c2175c0aa8239029a0f941f985db04fe0c242f185df04e6173c26f84e1092e174c13b82b705da066415781ef055209940fa818d0846109418081850b1e09f40be80d7024a04e40ba80e5025a04f40b680b7018e047c09782950b82159c14684ad0912096c2d783c5084e15da2eec0010016002400a8007002600441a4845d08be116c233837b097e12f41d783a9074e10ac1dd802702ae00f40218267008a094411085d7047205341f283f30bb609fc18485e30bbe09cc2e78197056a067c0d381af036e06fc16d81cd0baa09d417181df0bba137c27084d9092e09dc17581ed03e6176413e82ff06020c1c0fa820703de0bcc10e82ed04f2078424385e105ca159c249847b039e034409f82dd01ca052c0e082d5016605140dc85b70592092c136855306a208cc13884390ab91766000800b001e00441d483b5076e0eec0ab804304a2175c0aa8239029a0f941f985e30bbe129c25485c101c2047c0a380e5025a052c05a8121028215842b883d7078a15ca2eec0010016002400a80070026004422e846108b6116425f84bd07520e9c1d283b5076e0f3c21583bb02ae010c023825d04ce011412883b107660884129825702b2056c142815d02c2175c0aa8239029a0fcc2ed827f061207f42f185df04e6173c0cb82b5033e069c0d781b7037e0b6c0e685d504ea0b8c0ef81e504f60bec2ee84d7099a098c2f0827905e20bcc17c81e70602078413e82e5094e12a40e782dd038206e40d881a903420adc0cc82af055209940c68425030a163c0be812502ea04b40b68111052a15c414683c504b5178600883a70776055c02182510bae08e40a683e507e6178c24385670b7204fc0a581448bbb00040058009002a001c009801108ba117c22d8467097a0e9c1e7842b0776055c13385d7047205341f283f30bc6177c13985cf032e0ad40cf81a7035e06dc0df82db039a175413a82e303be09dc2d882eb01920bcc072827901a2121c2b345d58002002c0048015001e001c009801108be118422d846706f612fc25e83a9074e10ac1dd815704ce011411085d702aa08e40a683e507e6176c13f830903fa178c2ef82730b9e065c15a819f034e06bc0db81bf05b607340ea81dd08da1254231827704f60ba417d85d503de0bb40f081d903a20b7c0e181bb036606ac2ee85e104f20bc417c830104fa129c25c84a90bb2038408f814701ca04b40a580b90196033c09081410b8e159c2b884c7098210d41e885b50b011776000800b0012005400780070026004422d84bf097a0ea41d383a50856055c021804704ce0114128832d0442175c0aa8239029a0fcc2ed827f0612178c2ef82730b9e065c15a8269057e0af415b81a9055e06c413281b9084610942c781c101ae041409282dd01ca043c09681cf019e03b408f81d70b8e077c26182eb03da0bcc17c8279060209f425c84b70bba161421d85be8b9f00040058003001e001c0098459076a0edc1e7804704ba0ec41d9825304ae05640ad828502ba05840b2829302d605cc0bd81830316064c153818d04c60614206817d04b605d4146816d052917560048015001e001c00980050022119c25f83af07520e9c1dd802302ae010c02282510442175c0aa8239029a0f941f985db04fe0c242f185df08e211d423c84a30922158413c80d101f6048417880e5021e04b417c80bd019a033c076811f0602171c13e84c70986129c2c285bf0b8610ec25685bd045e100c2c345df8002002c00480150006003c0038013000a004422f846108b6116425f83a9074e0e941da83b7079e10ac1dd81570086011c12e8267008a09441d883b3065a0884129825702b2056c142815d02c2175c0aa8239029a0f941f985db04fe0c240fe85e309b6133c225844d04f609dc12d826305f60a340f7829505da05b40f0817503b205f40e88185039606340e282a9037a06640da82b7035a06840d481b1037207040e381cd03aa077417485df0baa11c423a84a30922158413c8121025e0bc4096813d0b9e047c09c827d094e17642c7826904ca0b0415c82b08bbf000400580070026004422e8467074e0f3c21583bb02ae011c19685d7047205341f283f30bc609d42d882e305ca03240ef81cf01ca0bac0e480d105e6070c2b382790376121c0d9826903560afa2eac01107520e9c023832d0bae055423185d5097209f42e781ed05e20bac13c81df0bc2075c13481cf057e07240d581c3037606ca2eac0010016002400380130022116c23383af07520e9c1d2842b02ae010c023826704a20cb42eb8155047205341f985e30baa09a415f82c103560ae40d982b1037609940e18423084a07242c781cf01ae04940eb80e5025a077c066811f05d607b417985cf04f209f425b85dd0b86100421c85bc8bab0ea41d385d702aa178413c82f10b9e09f425385d48bc300441d383bb02ae010c12885d7047205341f283f30bc6121c24785670b6e04fc0a581448bab002c004800700260014008846706f60eac1d283bb02ae010c12885d7047205341f283f30bc612a42ec80e1023e051c072812d029602e405f80cb024204940a085610ace15c41ed840f090e10d420083d10b1e16d42c685808bc700040058009002a)) (q (ReplayFast.packedGroup 4 0x10ac1dd81570086011c133804504a20cb411085d702aa08e40a683e507e6176c13f83090bc6177c13985cf0baa09d42e882690bba1354238847504ee1584068812f01ca04f406481390b62137c27084d90bb209f418081f503de0bb40f082e5039e0b740e081b9036206a40d082b7055e0994211858e8ba300040058009002a001c009845d08be118422d84bf097a0e9c2158267008a08842e885db04fe0c240fe85df04e6173c0cb82b50baa09d415e81a9036206e40e082dd039e0b940f081e703da178413185d304f20bcc17a82fb05da09ec24b82768bc3002400a80070026117c23084bf008a08842ed827f061207f426c84cd04f609dc17d81ef05d9174e000800b00120054003801300221174230845b08b212fc25e83ad07520e941da83b7079e10ac1dd81570076010c023825d04ce0114124825107620ecc110825304ae05640ad828502ba05842eb8155047205341f283f30bb609fc18481fd0bc6177c13985cf0baa09d42e9827b05f60be40f7830103d209f40f184a705ce074416f81c3037606cc0d582bf056e066415782a904ca063421281850b1e05f406b8125027205d4072812d027a05b405b80c7022204bc14a8567051a122412d83c5084e15dc2b884ad0b5d174e000800b0012005400380130022117c22d8459097e) (ReplayFast.packedGroup 1 0x2002c0048015000e004c002801108ba117c22d8467097e12f41d483a5079e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x4000000000001000000000000202008280000082000000000400820041010240 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000000000202008280000082000000000400820041010240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b044d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xad40cf81a7035e06dc0df85dd08260fe41e1840b0892175c139829502da05d40be8185031a0aa40cc82b7034206a40d881b903820b740e785cf0bbe09d42d882e509aa135c27a81e10b7609fc0f3827906120bcc0fe82fa8b9f00040058009002a003c00380130022117422d84bf074a0edc1e7842b07a6010c13382510bb205340a883e907ea054c0aa840707f615e406a8101022604c4072810f025a04f405d80cf01da03dc07c8125026e16141fe85cf0b06099420082b10ad20ae422881a3035606cc0dd81c305be07440ec82e703c209d42e9846d08ee17242e345dd80120054001800f000e004c008845d097e12f41e980370076010c12482510bb205340a883e907ea055420383fb0af20354080813101ca043c09e80cf01e603dc07c81370bba0f14206844b07ce09cc16d81cd0bc6179423685c709c6139c2e485b3048a16ac21b84530ad91796000800b0012005400780070026004422e8467097e0ebc1d483a7079e10ac1e98043008a094411085d9029a05441f483f502aa101c1fd857901aa044c09880e5025a04f405c80c9019a04a409b813b04ea16c417184d509ae13d426881df0b7609fc2c081e504f20c2420c841505e215c417c830104fa170c25685bc8bc700040058015000e004c0088467076a0f3c21583d3001a011c18785d9029a05441f483f502a6055420383fb0af20354080813101ca043c09e80c901ce03ac09b8499093615a41e6855f0bbe16c426a84d10afd177e00a8007002600441e985d9029a05441f483f502aa101c1fd857901aa0394067846d09d6171a2eec0010016002400a80070026004422f845b08b2119c25f83a9074e0e941da83b7079e10ac1e98043008e0974133804504a20ec41d9822104a6095c0ac815b050a05740b085d9029a05441f483f502a6055420383fb0af2035408980e5025a0324092812904b60a3414a816d02ea05f40c2818d0552066415b81a1035206c40dc81c1038e07340ea81dd0bc209dc2d882e90bba126c25c84eb094609f413f830906020be40f682f105d609e40ef85bb03ae12040e78593039209940e182b103760ae40d981ab034517762ee85de8bc300040058009002a003c00883b5076e0f4c2ec814d02a20fa41fa8155080e0fec2bc80d501ca02d426784cd0ae5177e000800b001200540038013000a004422e845f08b612fc1d483a508560f4c021800d008e099c0228251065208842ec814d02a20fa41fa8155080e0fec2bc81010262043c09e80ed01de03dc09d846d04ee177c2c28475084a138c2d9826504fe0ac418482b9034606ac0d981bb038607240e781d703be0bac0f682f9060209f42df84ab095216522efc0010016002400a800f000e004c008845d08b612fc1d483a7074a0ed41db83cf08560f4c006804704ce011419482210bb205340a883e907ea054c0aa840707f615e406a8101022604c4072810f025a04f405a80bb01da03bc07b8125026e130c1fe85730b9e160c2798265080209fc158856d06120ae40fe81a305f606ac0d981bb038607240e781d703be0bac0f682f305f209e4180849104fa16cc25584a90b291776000800b0012005400780070026004422e845f08ce12fc25e83a9074e0ed41db83cf08560f4c021800d008e01141288329044217640a6815107d20fd40a98155080e0fec2bc80d50202044c09880e5021e04b409e80b5019203bc07b81290276104421b85dd04e615cc16e84f1099a073c13f82770b62075c18481df03fa0bac17d81ed05e60be413c8301092209f42d985b70b7e10fc2ca45dd8002002c0048015000e004c008845d08be116c23384bf07520e9c1d283cf08560f4c021800d008e099c0228251065208842ec814d02a20fa41fa8155080e0fec2bc80d50202044c09880e5021e04b409e80c901de03dc094813b09e6133c13f82770b620c2417481fd05f6177413282b10572068c0d581b30376070c0e481cf03ae077c17581ed05e60be413c8301092209f42d985b70b7e10fc2ca45dd8002002c00883a9074e0e941da83d3008600340238251061e17640a6815107d20fd40aa840707f615e408081130262043c096813d01ce03ac092813b0b26163c20b843d083616fc2af827d0afe0c0424882f905e209e22edc0010016002400a800f000e004c008845d08be116c22c84bf097a0ea41d283b5076e0f3c21583d30086011c12e8267008a09441d883b30442094c12b815902b60a140ae816102ca0a4c0b5817302f6060c0c585d9029a05441f483f502aa101c1fd857901aa0404089813101ca043c096813d016a03b4092813b09be138427b84db09b2125424b84dd0b8609fc139826304ea09dc13e8309054e0c040fa81ef05da078417281cf05ba07040dc81b10352068415b82af04ca10942c98585084e0fe42b945d982ae08e40a745d78002002c001800f076a0edc02383b10766094c12b815902b60a140ae816102ce0a34144825b078e09622eac009002a001c0098461097e0114110820503fe07dc17e81fd04f60c2427b827e8ba7001c009801108ba117c23083a7008a088410281ff08da12542d9827704f6124417682fd05ea09e22e8c015000e004c22f83a7008609440f482ef05ea09dc13c84d509ae16ea2e7c00100160054007801300220e941db83cf0086094421285930b0a131c21484dd0b05) (ReplayFast.packedGroup 6 0x2002c00480150006003c00380130022117422d845908ce12fc25e83ab074a0ed41db83cf08560f4c021804704ba099c022825107620ecc110825304ae05640ad828502ba05840b2829302d605cc0bd8183031617640a6815107d20fd40a98155080e0fec2bc80d50202044c09880e5021e04b409e80b9017e03240758125026e17442ea84df0932126c25085b104ea135426b84f5099e1334268827f04e6098c2bf8309054e17840f481e305ce074416f81c3037606cc0d581a30572176c1e383cb0b1e15a420083b90b1a16022eac0010016002400a800f000e004c008845d08be116c22c84bf097a0e941da83b7079e10ac1e98043008e0974133804504a20ec41d9822104a6095c0ac815b050a05740b08165052605ac0b9817b0306062c2ea81f10bb205340a883e907ea055420383fb0af20354080811301ca043c09680b501da04942ee84e109ee136c26c8495092e137413f827304c609d413b8309054e0bbc0f182e703a20b7c0e181bb036606ac0d182b90bae16141fc85730bc20bb40f082e5039e0b740e081b9036206a40d082b7055e099420f858e8bc30ea41d385d50ba207bc17a81f504f20c04259827c8baf00040058009001e001c009801108b61164233837b075e0e941da83b7079e10ac1e98027006a00f4023825d04ce0ec41d9832904a6095c0ac815b050a05740b08165052605ac0b9817b030617640a6815107d20fd40a98155080e0fec2bc80d50262039409e80b3016a02f409b85d104961094208841304ca15cc15882af078a0f9c15482b70aba15b42b482a103420afc11984690486105416282690b1609ac19e853104c201a41a5807300ae154a2eec0010016002400a800f000e004c008845d08c2116c22c8467097e12f41da83b7079e10ac1e9804704ba099c02283b107660884129825702b2056c142815d02c20594149816b02e605ec0c1818b0bb205340a883e907ea054c0aa840707f615e406a813101ca04f405c80c9026e09ec2ee82750b62135426b84f5099e1334268827f04e6098c18482a703fa0bec0f781e903c60b9c0e882df038606ec0d981ab03460ae42eb8411082617841e283e70ad210542c045d78002002c0078011076e0f3c1e985d9029a05441f483f502a6055420383fb0af20354080813101ca043c09e80bb01d603b409b857f0bb60fe41e585850ad20ff420085828bb700040058009000e004c008845b08b2119c1bd83af074a0ed41db83cf08560f4c00d8027005e00d401e8043001a011c12e826704a20ec41d9830f0652094c12b815902b60a140ae816102ca0a4c0b5817302f6060c2ec814d02a20fa41fa8155080e0fec2bc80d50202044c09880e5021e04b409e80b30172039c0908125026e174412585e10abe0f141f383cd044e15742c085670b1e15c41198441083208f4132824305620abc15482b705420afc1308269069614c42a9806900e6015a2eec0010016002400a80070026004422f845b08b212f41d483a7074a0ed41db83cf08560f4c021800d008e0974133804504a20ec41d9830f0442094c12b820502b2056c142815d02c20594149816b02e605ec0c1818b0bb205340a883e907ea055420383fb0af20404089810f025a039c07581250ba211e424684af08da09e413e827706060bec17982eb03be075c0e781c9038606ec0d981ab03460ae42ee85db09e613c4139826305ba0a9c0e081b9036206a40d082b7055e09942c9858f0836105c20e855f0afd1776000800b002a000c00780070026004422c83a5076a0edc1e783d3008e09741d883b304a6095c0ac815b050a05740b085d9029a05441f483f502aa101c1fd857901aa039406784c5084a138c13182650b8e0ac422582a904b606341468185052a05f40ba816c8bb700040058009002a000c00780070026004422d8459097e0ed41db83cf08560f4c023825d04ce01141d883b30442094c12b815902b60a140ae81610bb205340a883e907ea055420383fb0af2035407280cf04fe0c2418082f905e20ba40ee81d5039a071c0e081b9036206a40d082b70332176c0c6818502fa05d40b68295051a096c206844b0b8d176e00a800f00220e941e9804304a217640a6815107d20fd40aa840707f615e4089812d024a064c15482af04c6099426385928ba300040058009002a000c00780070026004422e845f08c2116c22c8467097e12f41d483a7074a0ed41db83cf08560f4c021800d008e0974133804504a20ec41d9830f06520884129825702b2056c142815d02c217540f885d9029a05441f483f502aa101c1fd857901aa040408980e5021e04b406480e701d603b407780f7024a04a42e881e30bb609ec2ee8263098a131c27884cd089a102c20684c30982164c13f82770b6209cc12d826506120a340fe829505f605b40ba817d030a06340c982af056e06840d481b10372070416e81cf03ae077c17581ed05e60be413c8301092216dc13e857f0972157c2c285b3090e10dc2ca45dd8002002c00480150006003c00380130022117422d845908ce12fc25e83a7076a0edc1e7842b07a6010c023825d04ce011412883b107660884129825702b2056c142815d02c20594149816b02e605ec0c1818b0bb205340a883e907ea055420383fb0af2035408980e5025a032409482a7032e))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x4000000000001000000002000200008280000082000000000400810041000240 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000001000000002000200008280000082000000000400810041000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x210459)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x6d40d681a50576176c25d827f061213e41f383c50baa11fc210848507ea0fcc2ec817702fe061c0c782ab03360acc15c826503460e4c1c682c704f209ac17885df05f2129c180827c8bb300040058007002611641da83b7079e011c12c825d07620ecc129825702b2056c142815d0512059c14a816f053a0a5c12f8169062a0a2c12a815f050e0a0a2efc0010016002400a8003000e004c22e845f08c2116c22c83b5076e0f3c21585190a26143c285802f0086011c12c825d04c6099c13b827b008a09441d883b3061e0ca4110825304ae05640ad828502ba0a240b3829502da05d40be8185031a0aa40cc82b7034206a40d881b90382071c0e681d503ba0ba42e781550bbe176c25d836f04fe0c240fe82fb07260e3413c82f105e60be417581fb0602077c183827d03ae0b8c10381cf04ea084c0e484b90a6e070c11e833d068606ec0d982cb035609b415f84ff04d212c425484310b7e168407080e501891756000800b0012005400180070026004422e845f08c2116c22c83b5076e0f3c21585190a26143c2858157006a00ec021804704b20974131826704ee09ec124825107620ecc187832904a6095c0ac815b050a05741448167052a05b40ba817d030a06341548199056e06840d481b1037207040e381cd03aa077417481eb05ee173c0aa8239029a177c2ed837509760dbc13f85d50572066c15882ab031e061c0bf817702de0a5c0b4828b02be0a1c14185d906fa0e4c1c685d703660b2c0d582c5057e09ac2ee853700f2084c046820701160c1c2a881fb05fe090c17c827d03da0bc425382eb04f2077c28282e304ea12e425b84910b7e16ec08f812d0251177600b8157005e088c2e78239029a08f419e8343067609a4136825509fe140c21883cd0b42159c06280e501a1175e00480150006001c009801108ba117c23085190a26143c0ab8035008609dc13d804504a208842e78155047205342ef85db09760dc413f830903fa0bec0f782ed03c206ec0e181c9039e075c17281df04ea0bac0f682f305f209e41808505092209f425384b9096e16ec094812d023e16fc12184ab0bad17662e781550bb6099421185d88bb700040058009002a000c00380130022117c230845b08b20ed41db83cf085614342858157008e096412e826304ce0ec41d9825304ae05640ad828502ba0a240b3829502da05d40be8185031a0aa42e78155047205342e981c5037a06d42ef85230b96176c05484f907ce0f1413580b1058e02bc0d1855905720e641588265084610842ee45df8002002c0048003000e004c22f8461008e0ec41d9839f06e6148c2ac80a9016202ba2eac0010016002400180070026117c230804707620ecc2e981c5037a06d40d182c704d617541bc83730a46156405480b1015d175600480150006001c00984610a32144c13d80450442176c25d836f04fe0c242ea81fd05f5176e000800b0012000c003801308be118402383b10766148c02580a1015201cc05380b100d6027405785db074215622eec0010016002400a8003000e004c008845f08c2116c22c83b5076e0f3c215850b002e00d4021804704b209741318267044609441d883b306220ca4129825702b2056c142815d0512059c14a816d02ea05f40c2818d0552066415b81a10b9e05542e981c5037a06d42ec8523009602840548073014e02c4035806d013a02bc2ac83a307420e7c2ed826b058a0b1c0d981a305a60ae41588265084a107c2c98125025a04442b88569048610dc2a5826e8bb7000400580070026117c22d802b008e0ec418783290a7614e41a182370a691766000800b00120054001800700260044230845b08b20ed41db83cf08561464289850b002e00d401d8043008e096412e826304ce09ec0228223049209441d883b3061e0ca4110825304ae05640ad828502ba0a240b3829502da05d40be8185031a0aa40cc82b7034206a42e7815506e60dd425d837106de09fc18481fd05f6175415c82b104ca10942c9841f01ae0494072812d016e04442bb85710ad213fc12184370bae06cc16582c504da09ac1a183570a6e01ac03c8073011a0144042808b0a7e154419785268baf00040048015000e004c22f84610a26143c023827704f60c4419485d3038a06ec16981c304de07242a381cf042e075c10381df060e0bac0fd82f903d917560008009002a001c00980050022117c23085130a1e055c0178043008e09dc13d8251061e0ca42e78239029a174c0e281bd036a06b40d182c103560b1c0d982cd04d606ec0e181c9039e075c0ef82eb03da0bcc17c81fb060e081c10985390a6e11bc1b0823d067a0d0c13c826904da14142dc843109fe037c2d080e50189174e0048015000e004c22f84610a32144c287850d04ee09ec0228221040a07fc17e81f105de078c0ed81d303960b840e8827303b212ec0f0827f05da0c240f781fd05f51746000800b0012005400780070026004422f846108b611641da83b7079e10ac28c85130a1e143428581570086011c12c825d04c6099c13b827b008a09441d883b30442094c12b815902b60a140ae82890b9e055411c814d04b615cc2e5828f016a12ec14b80e504fe05bc06b830902ee07f40bf82fb030e07bc0c782ed055607840ec81d1039607140de81b5035a069415d82b304ca108c212842109fa164a2e7c151029d) (q (ReplayFast.packedGroup 3 0x11c12c825d04c6099c1d883b304a6095c0ac815b050a057414485cf047205342e981c5037a06d40d681a5057606741568191031206040bc81710532176c12d85d1051e0a441c9838d052e0a2c0b7829f02be05dc143817f0506061c0c782ab03360ae40d181ab0366175c1fa83f304be0c5412a45db8002002c0048015000e004c008845f08c2116c22c83b5076e0f3c21585190a26143c2858157008e096412e826304ce09dc13d804507620ecc110825304ae05640ad828502ba0a240b3829502da05d40be8185031a0aa40cc82b7034206a40d881b90382071c0e681d503ba0ba42e78155047205342e981c5037a) (ReplayFast.packedGroup 0 0x800b0012005400380130022116c22c83b5076e0f3c215850b02ae)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x8000000000001000000000001200008240000082000000000400800051000200 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000001000000000001200008240000082000000000400800051000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xa140ae816102ca0a4c0b5817302f6060c0c582a7032e0ad4111824902da0a6c14a825f02ce0cb40b1826902be0af414381a9058a0a0c165826b04aa09b42b383430b49175e000800b00120054001800f000e004c0028011077e0ef41e0845d08be118422d845908ce0ed41db83cf0856144c287850d0a16005c0148157006a00ec021825304ae0974131826704e609dc13d81590446092412885cf02a6055411c814d0bae0bec0f782ed03c207640e882df038606ec0d985db0846109421084fd0b26035c082812502720394087812d027a02d405b80c901ee044408c811f025e15cc2d883e7078a107c23185770ad215c428084ff086e126412185a9046a176415b8199055206340c2817d02ea05b414a816702c6057c143828304aa15842b3847108d610fc2d945d980120054001800f000e004c1e0845f08c2144c287850d04e609dc13d81a1035217640d882f9037207b40e082eb05ba077c0eb81ce8bb700040058009002a000c007800700260efc1de83c108be118422d8459076a0edc1e7842b0a26143c286850b04a6095c12e826304ce09cc13b827b02b2056c142815d02c20594149816b02e605ec0c1818b054e09942ed82af05f20adc0f681a105d606a40ef81b103ae06e40e782dd03811786000800b00120054001800f000e004c00283bf077a0f0422f846108b611641da83b7079e10ac28c85130a1e14342858017003e00a40158041008e094c12b825d04c6099c139827704f605640ad828502ba05840b2829302d605cc0bd818303160a9c0228223061e0c4419482210b9e054c18f827f0ab20c2402c807b014a07f4039808d014e0bec02d805f00c601a40358071011202740f7852505da0e241c0837f045607840ec81d105be070c0dd81b30bc2093c2f1851b046a0dac298834d0bca099415782b703420b141358537046e14d22f2c0010016002400a800f00220ed41db850d0a16005c0ab803b0086088c12482510b9e055411c814d0846109421084fd0b22035c09280e5025a02d405b8111023215cc1f383c50aee15a42b88501086e16a22f1c0050042011c2e7815306360d2418c822d06ce0da429445e18002002c00480150006003c003801300220efc1de83c108be118422d8459076a0edc1e7842b0a26143c286850b002e055c021825304ae0974131826704e609dc13d815902b60a140ae816102ca0a4c0b5817302f6060c0c582a7032e0ad40cf822304a2173c0aa8239029a156c2ef826b05860b140d881a103720adc0e082af05ba09940e78423084a108427e81d70b22077c06b812505d6039409681ed016a02dc08882f90ae60c041f383c504fa15dc2b884ad09fe174a2efc001000a011c187832906c214ea2eec0010012000c0078007002600141e0845f08c2011c18783110b9e054c18f837d073214942ac805f00e601622edc0010016002400a8003001e001c0098005077e0ef422d8459076a0edc1e7842b0a16011c129825704ba098c133815902b60a140ae816102ca0a4c0b5817302f6060c0c582a7061e0c4419485cf02a60c7c1ce8399074209f41328301055e080c15b82070342082410982c50a4a09ac1bf853a8baf002400a8519008a088410281fd06060c2413e839d04fd1756000800b00120054001800f000e004c00883bf077a0f0422f846108b6116423383b5076e0f3c21585130a1e143428581570072010c129825704ba098c133827304ee09ec0ac815b050a05740b08165052605ac0b9817b0306062c153804504a2088410281ff05fa173c11c814d01a604440a080e5025a052c05a80b70192049409481470ae616c427c83e70aee1444123850109fe17541ce839b07320e842eb8265055e0adc0d081a9036206e40e082dd039e075c0ef82eb03da0be42ec81bb03860b7c0e881d903c20bb40f782f505f609e418184910b7612dc13e45d98002010c0238251061e0ca42e7815503660b2c0d582c504da0afc135834304d214ec109820704060c0413e84a7097212c425485be8baf004402182510b9e055421285908bab00040058009002a000c00780070026001400883bf077a0f0422f846108b611641da83b7079e10ac28c85130a1e14342858043008e094c12b825d04c6099c139827704f605640ad828502ba05840b2829302d605cc0bd818303160a9c0228251061e0c4411085cf02a6055418f827f0ab20c2402c807b03fa01cc04682fb00be02240f7852505da0cdc1bf81e103b2074416f81c30376174c0d481a1056e0abc13284250b21174e0d882cb037209b416b83570a7a0d4413845d18002002c00480150006003c003801300220efc1de83c108ba117c230845b08b20ed41db83cf08561464289850f0a1a142c00b8157006e011c129825704ba098c133827304ee09ec0ac815b050a05740b08165052605ac0b9817b0306062c1538197056a067c02282230442173c0aa8239029a0ddc1228347068a09fc1358309058607f40d882fb037207bc0e082ed05ba07840e781d905ca074413a82df08c6070c0dd82d1036609bc162849d086e068415e82b703320aa40c6818502fa05d40b6829b052a059c146816304b6057c1e28287050609541e683f30ba20cb41348465088a169c2b580f1021e03f22e8c01702ae088c2e781550472053412f840707d215a42bc8137027a04c22e7c151029d) (q (ReplayFast.packedGroup 6 0x16c02f806300d201fc292838106fe0cd428e85dd0bc6146c11a834d06d614c22eec0010016002400a8003001e001c0098005077e0ef41e0845f08c2116c22c83b5076e0f3c21585190a26143c286850b0086011c129825704ba098c133827304ee09ec0ac815b050a05740b08165052605ac0b9817b0306062c1538197056a067c0228251061e0c4411085cf02a60c7c2e885dd0bb6175c13f855906120164039805f00d601c4292837f04fa156c18085df05f209ac0f682c305d606c40ef81b903ae07040e782dc8baf0004004800502ae011c18783110b9e054c11c831f063605342f083e107be17442ee85db073a0e8429585d701360cd405380a30a49176e000800b00120054001800f000e004c0028011077e0ef41e0845d08be118422d8459076a0edc1e7842b0a26143c286850b02ae0104021804704a6095c12e826304ce09cc13b827b02b2056c142815d02c20594149816b02e605ec0c1818b054e065c15a819f04a20c3c18883290b9e054c0aa8239063e0c6c0a685e107c20f7c2e885dd049e129c2ed839b074214ac04d80ad041a029c0588207014602ac101852503fa0dfc17d853b03de09ac17682c303c206c40ec81b903a2070416f82dd0386073c0dd81d705ca06cc0ef8275058a0bac0d082f3056e09e415784850a0a124425b85bb04ca04d421284fd0b2604f409c45db8002002c00480150006003c0038013000a00441df83bd0782117c230845b08b20ed41db83cf08561464289850f0a1a142c00b8019003e055c021804704a6095c12e826304ce09cc13b827b02b2056c142815d02c20594149816b02e605ec0c1818b054e065c15a8045044609441878311065208842e7815302aa08e418f831b029a17841f083df044a17442ee827f0ab20c2402c807b03fa01cc04682fb00be0194034806b00e201fc0f785250a56156c176838106fe08ac19a83910bbe078428e826b03b2074416f81c3037606cc16281a1057a0adc1578265084a108427e859301ae0494072812d016a04442b983c50ae212a4134834d0a611746000800b00120054001800f000e004c0028011077e0ef41e0845d08be118422d8459076a0edc1e7842b0a32144c287850d0a16005c0ab804704a6095c12e826304ce09cc13b827b02b2056c142815d02c20594149816b02e605ec0c1818b054e065c15a819f008a088c18782210b9e054c0aa8239063e0c6c0a685e107c20f7c1bb8347068a174413f855904d60cbc195830900b20b0c0fe807303620bec032806f037207bc29581c105da11bc2aa82dd03c20e5c0e781d903ae0b940e881df04ea0b7c1758463038607b40dd82d105f206cc165826f06020b14136849d04fa0af425582690862119425885b30b3603dc08781068bc300040048003001e001c00980050782117c230801b008e0c3c2f08335062e089c19585db06ee0e1c2ac851f00b201cc02e45db8002002c00480150006003c0038013000a00441df83bd0782117422f846108b611641da83b7079e10ac289850f0a1a142c0ab802f0086011c129825704ba098c133827304ee09ec0ac815b050a05740b08165052605ac0b9817b0306062c1538197056a067c128830f0622173c0a9815504720c7c0a685dd0a4a017c03a820900e6023410380590102080c2ac851f03fa0e741cd823d06760bec13581ef05860bb40d881e1037207640e081d105ba0b7c0e781c303ae0b940dd81df04ea06cc17582c503da0bcc0d082bd05f209e415b82690602121424882af091e09f42db8265094e04d421284fd0b2604f409c45e18002002c00480150006003c0038013000a0efc1de83c108be118422d8459076a0edc1e7842b0a26143c286850b008e094c12b825d04c6099c139827704f605640ad828502ba05840b2829302d605cc0bd818303160a9c022830f06220ca4110820503fe0bf40f882ef03c6076c0e982e1038a06f40da85cf02a6055418f85d10bba17841ce839b0742175c25385db04ca0abc15b85d503560b1c0d9826b0376070c16f81d103b2078417681ef05f607f410182070412084c292837f0a751756000800b00120054001800f000e004c00883bf077a116c22c8467076a0edc1e7842b0a16005c013802902ae011c129825704ba098c133815902b60a140ae816102ca0a4c11185cf02aa08e40a681a3057e0ae415882a9031a06140be817502da0a6c14a8167051a058c12d815f09f20f9c1e28287050609541e683f30baa08d4196825f07f60fa42bc80d5022604c4072812d027a02cc05b80c1024204dc2ae85770ace15c422a84570466165a2eac017044609a42ea84a90ae1176e000800b00120054001800f000e004c00883c108be118422d8467076a0edc1e7842b0a26143c286850b002e055c01c8043008e098c133827304ee09ec022822304a20c3c1948221040a07fc17e85cf02aa08e40a68425084213f42c980d7024a04e4072812d027a02d405b80c90222047c09781330ae616c41f383c5083e12e42bb85710a2a091c28084ff0952170c25b84af04f20bd417681e103b2074416f81c3037606cc2ed817502fa06140c682a903320adc0d085d903520b14135833d0ba614ec028807300d5176e000800b00120054001800f000e004c1df83bd08b611641da83b7079e10ac28580170076011c129825704ba098c133815902b6) (ReplayFast.packedGroup 1 0x80090006003c0038013000a0ef41e0845f08c2005c00c8029008e088c18783110652173c0a9831f0bc208942e885d70ab2016403d8073011a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x8000000000001000000000001200008240000082000000000400800061000240 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000001000000000001200008240000082000000000400800061000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x3b40798111022e046409985b10ad215bc231843907a210b41dc82430bbe161425c84a1093e12742d685a90aea08d41eb83db0b32160411e85050a06168a2efc0010016002400a8003001e0edc1e7840b0a26173c0a9815507fa160a2edc0010016002400a8003001e001c00980050022117c230845b08b20ed41db83cf08560f1c20585130a1e005c0ab802f0086011c12d825d04c6099c13b827b044609441d883b3061e0ca4129825702b2056c142815d02c20a3414a816d02ea05f40c2818d0552173c11c814d0ba607140de81b5035a069415d82b105660ae415581a3031e06ac163818703660b34135817f037605dc0e1816f03920a5c0e7828f03ae058c0ef815f05d60a1c0f682f305060be40fd8307040e084c29c853708de0d8411e8343067609e413682550a0a16e421783d70ac605140a5813e8bb300040058009002a000c00780070026004422d845908ce0ed41db83cf08560f1c20585130a1e005c0ab80410086011c12d825d04c6099c111825107620ecc129825702b2056c142815d02c20a3414a816d02ea05f40c2818d0552173c0aa823907f2104c0a685d3038a06f40da81ad034a0aec13084fb0812100420185d90bba176c12785070b1202f408180e5021e034c06b80e101ea15b42c985b10952099425c82b10566170c15c82ab095e0b040c78269030e0cb40bf825f02ee0a722eec0010016000c00780070026004422d8459076a0edc1e7842b078e102c0ab804704b60974131826707620ecc129825702b2056c142815d02c20a3414a85cf047205342e981c5037a06d40d681a5057610841fa83f304ca0acc155818f030e05fc0bb816f053a0a5c12f828f062a058c12a815f050e0a0a2edc0010016000c00780070026004422e845b08b20ed41db83cf08560f1c20580170086011c12d825d04c6099c111825107620ecc129825702b2056c142815d02c20a3414a816d02ea05f40c2818d0552173c0aa84130ba607140de81b5035a069415d85db01ca034c06a80d70ba2164c1e4826505620acc15c82ab0346063c0d58187036605fc0dd8177038605bc14e81c9052e073c14782e502c609d40af8463050e0a0c12a83150af2097a2edc0010016002400a8003001e001c009845b08b2119c1da83b7079e10ac1e3840b0a26143c00b804704b60974131826704460ec41d9825304ae05640ad828502ba058414682950b9e054c0aa85d3038a06f40da81ad034a0aec05e80c90b12161c2d8851707fe176c0968111022617441e4841d04ca0acc155818f030e05fc0bb816f053a0a5c147816302be0a1c1418255062a15e412f45db8002002c00480150006003c00380130022117c230845b08b20ed41db83cf08560f1c20585130a1e00bc021804704b60974131826704ee09ec12883b107660c3c194825304ae05640ad828502ba0584146829502da05d40be8185031a0aa42e781550826174c0e281bd036a0494094859304ca0ac415c81a303560b1c0d9826b0376070c0e481cf03ae077c17581ed05e60be40fd8301060e09f41038397042609e429b8491047a16e22ecc0010016002400a8003001e001c00980050022117c230845b08b20ed41db83cf08560f1c20585130a1e005c0ab802f0086011c12d825d04c6099c13b827b044609441d883b3061e0ca4129825702b2056c142815d02c20a3414a816d02ea05f40c2818d0552066415b81a1035206c40dc81c1038e07340ea81dd05d207ac17b85cf047205341c9838d0bb2073c0e481c3037606cc16581ab058a068c15f826b0572066c155818f030e05fc0bb816f052e0a3c0b1815f050e0a0c2ed827d05fe0c0418382f9040e0bc410982790a7214dc242850508de08f419e83430b7209a413680df085e10c407280b30ab9176e00b80470446173c0aa83f90a0e162405e80e501a617442b683c90952095419582688bb3002400a80070026004422e845f08c2144c2878157008609dc13d82510b9e08e40a681d705ca077c13a82eb03da0bcc17c827906021214282849104fa141c25b85890b7602f407280de8baf00040058009002a000c007800700260014008845f08c2116c22c83b5076e0f3c21583c70816144c287801702ae00bc021804704b60974131826704ee09ec111825107620ecc187832904a6095c0ac815b050a05740b0828d052a05b40ba817d030a173c11c814d0ba607140de81b5035a069415d819d055a0a8c15282ab030e066c0bf82b902ee068c0b781ab058e0a5c0d982cd04d60a3c0dd81630386057c0e48287039e0a0c0eb81df05d607b417982f903f60c1c10382130a7214dc2378361047a0d0c19d827904da095424285050b7210bc1eb8563028a052c09f45d58002002c00480150006003c0038013000a117c230845b08b20ed41db83cf08560f1c20585130a1e011c12d825d04c6099c13b827b07620ecc129825702b2056c142815d02c20a3414a816d02ea05f40c2818d0552066415b81a1035206c40dc81c1038e07340ea81dd05d207ac17b85cf02a60df41c98325064e09f429782ff041e081c18345d380120054001800f000e004c22f846108921464289850f04ee09ec0228221040a07fc17e81f105de078c0ed81d303960b840e8827303b212ec0f0827f05da0c240f781fd05f5174600b82230b9e05541fc8409080215a22e7c151029d) (ReplayFast.packedGroup 4 0x2400a8003001e001c00980050022117c230845b08b20ed41db83cf08560f1c20585190a26143c0118157008e096c12e826304ce09dc13d804507620ecc110825304ae05640ad828502ba0584146829502da05d40be8185031a0aa40cc82b7034206a40d881b90382071c0e681d503ba0ba42e78153047205341b984bb06de09fc18481fd05f607bc17681e10bae176411785db07de108424285dd06fa0e341928323064e09e429782f1041e0be4103830703f5176e000800b00120054001800f000e004c002801108ba117c230845b08b20ed41db83cf08560f1c20585130a1e00940ab8043008e096c12e826304ce09dc13d825107620ecc129825702b2056c142815d02c20a3414a816d02ea05f40c2818d0552066415b81a1035206c40dc81c1038e07340ea81dd05d2173c0a9815504720fe4209814d0bb617841be838d04620c841928323064e175429784a7041e081c18381fb05f207b417882eb04f2077c28282e304ea118c25c8491096e16ec06f810b01ca043c05d80ed0bbe16122f0c0010016002400a8003001e001c00980050022119c1e7842b08921464289850f002e00a40ab802f006a00ec0218223049209442e7815504720fe4209814d04ca107421184fd0b1e035c082812502720394087812d027a02e405d80c901d2)) (q (ReplayFast.packedGroup 2 0x6f40da85d70a4602a405880af0ab20e641cf85dd0bb209ac16381a305720ac413285e1083a108c2c785d1024a04b408845d98002002c0048003000e004c22f846108b600ac02383b107660c3c19485d70a46012c05080a900e6029c058806b013a02bc2ac83a1073e14e429d8333046e14d22ebc0010016) (q (ReplayFast.packedGroup 1 0x10ac1e3840b0086011c12d825d04c6099c12883b10766094c12b815902b60a140ae8161051a0a540b6817502fa06140c682a90b9e055420985d3038a) (ReplayFast.packedGroup 0 0x800b0012000c00780070026004422f846108b611641da83b7079e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x8000000000001000000000002200008240000082000000000400800051000240 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000001000000000002200008240000082000000000400800051000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183c3001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x2000000000000000000000000000000020000000 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x485090029)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
      by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
      ·
        have b78 : plus l z d 78 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_78)
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [29,157] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b78]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [6,9,24,28,30,47,58,97,103,126,129,135,153,157,204,255] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b14,b15,b23,b29,b48,b51,b63,b64,b67,b76,b78,b102,b127]) rfl
      ·
        have b78 : plus l z d 78 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [6,9,24,29,30,47,58,97,103,126,129,135,153,156,204,255] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b14,b15,b23,b29,b48,b51,b63,b64,b67,b76,b78,b102,b127]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [9,24,28,30,47,58,97,103,126,129,135,153,156,204,255] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b14,b15,b23,b29,b48,b51,b63,b64,b67,b76,b78,b102,b127]) rfl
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
      by_cases h_84 : (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1)
      ·
        have b84 : plus l z d 84 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 19 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_84)
        by_cases h_20 : (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1)
        ·
          have b20 : plus l z d 20 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_20)
          exact peel_all [41,169] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          exact peel_all [6,9,24,30,40,47,58,97,103,127,129,135,153,169,204,254] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b15,b20,b23,b29,b48,b51,b63,b64,b67,b76,b84,b102,b127]) rfl
      ·
        have b84 : plus l z d 84 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 19 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_84) (eq.mp a))
        by_cases h_20 : (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1)
        ·
          have b20 : plus l z d 20 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_20)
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
              exact peel_all [17,145] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [6,9,16,24,30,41,47,58,97,103,127,129,135,145,153,204,254] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b8,b12,b15,b20,b23,b29,b48,b51,b63,b64,b67,b72,b76,b102,b127]) rfl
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
              exact peel_all [9,17,41,135] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b4,b8,b20,b67]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [9,16,24,30,41,47,58,97,103,127,129,135,144,153,204,254] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b8,b12,b15,b20,b23,b29,b48,b51,b63,b64,b67,b72,b76,b102,b127]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          exact peel_all [9,24,30,40,47,58,97,103,127,129,135,153,168,204,254] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b15,b20,b23,b29,b48,b51,b63,b64,b67,b76,b84,b102,b127]) rfl
    ·
      have b63 : plus l z d 63 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 62 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
      by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
      ·
        have b78 : plus l z d 78 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_78)
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
          exact peel_all [29,157] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b78]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [9,24,28,30,47,58,97,103,126,129,135,153,157,204,254] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b14,b15,b23,b29,b48,b51,b63,b64,b67,b76,b78,b102,b127]) rfl
      ·
        have b78 : plus l z d 78 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 13 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
        by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
        ·
          have b14 : plus l z d 14 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_14)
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
              exact peel_all [15,143] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b7,b71]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [9,14,29,30,47,58,97,103,126,129,135,143,156,204,254] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b7,b14,b15,b23,b29,b48,b51,b63,b64,b67,b71,b78,b102,b127]) rfl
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
              exact peel_all [6,9,15,24,29,30,47,58,97,103,126,129,135,142,153,156,204,254] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b7,b12,b14,b15,b23,b29,b48,b51,b63,b64,b67,b71,b76,b78,b102,b127]) rfl
            ·
              have b7 : plus l z d 7 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 6 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
              exact peel_all [6,9,14,24,29,30,47,58,97,103,126,129,135,142,153,156,204,254] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b7,b12,b14,b15,b23,b29,b48,b51,b63,b64,b67,b71,b76,b78,b102,b127]) rfl
        ·
          have b14 : plus l z d 14 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 13 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
          exact peel_all [6,9,24,28,30,47,58,97,103,126,129,135,153,156,204,254] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b14,b15,b23,b29,b48,b51,b63,b64,b67,b76,b78,b102,b127]) rfl
