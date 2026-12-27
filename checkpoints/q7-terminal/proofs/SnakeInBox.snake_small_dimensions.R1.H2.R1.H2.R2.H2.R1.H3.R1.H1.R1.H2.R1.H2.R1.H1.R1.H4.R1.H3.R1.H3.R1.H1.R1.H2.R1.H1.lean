import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 83022725570691) (leaf 121506572230805))) (.fork (leaf 466329117457) (.fork (leaf 4407807) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 23 47 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565)))) (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 57842559) (leaf 141304224768221)) (.fork (leaf 4506053) (leaf 62129454243881))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 1228109365533442170262822191216))) (.fork (leaf 97318524526761) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656)) (.fork (leaf 54516201) (leaf 138005018271867))))) :=
  ⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130303738617901) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 4473269) (.fork (leaf 41206341687) (leaf 139103053717661)))) (.fork (.fork (leaf 434381398715) (.fork (leaf 21441080778755) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 113811198713999))) (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (leaf 440421933773) (.fork (leaf 138005018599635) (leaf 1074605100974805312646807699506))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4473219))) (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 124807926014083))))) :=
  ⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (leaf 601) (.fork (leaf 52828443) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 85218258280467) (leaf 460020114175)) (.fork (leaf 673) (leaf 69823350956079))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 89618989211651))) (.fork (leaf 4506029) (.fork (leaf 96211495673899) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 35737953542185))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 99509627953203) (leaf 136903762026649))))) :=
  ⟨⟨⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4424173) (leaf 102815008776219))) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 58384681) (.fork (leaf 72020360486915) (leaf 4489723))) (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(endC h 19 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 1178595087991454503742496931932))) (.fork (leaf 110511187370119) (.fork (leaf 132507057856721) (leaf 57285435)))) (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 56367819))) (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 4587983))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 96214717030447) (leaf 70927023808577))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 4538779) (leaf 48453926946))))) :=
  ⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (leaf 4424185) (.fork (leaf 58384741) (leaf 4571561)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313))) (.fork (leaf 15940131898786537499) (.fork (leaf 136905372803241) (leaf 136901614280873)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 44535523156041) (leaf 4440533))) (.fork (leaf 4587973) (.fork (leaf 66527500754985) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 4424177))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 107211712913411)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 732911281978543932467369525284) (leaf 72022507954179))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 51407077454) (leaf 453979579121)))) (.fork (.fork (leaf 623) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 62125695672361) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(monoC true 11 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 70927023349823))) (.fork (leaf 444985893593) (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319)))) (.fork (.fork (leaf 58203051) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (.fork (leaf 647) (leaf 1183538385630951721292142985310)) (.fork (leaf 55528894341157) (leaf 136905641205941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 9 19 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 4473267) (leaf 4530727))) (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 127008828317795))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))))) :=
  ⟨⟨⟨(monoC true 27 10 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 57105189))) (.fork (.fork (leaf 131403384741935) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (leaf 443643552467) (.fork (leaf 124805644050563) (leaf 58022805)))) (.fork (.fork (leaf 96214716899371) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 4588017)) (.fork (leaf 132503030833297) (leaf 4432411))))) :=
  ⟨⟨⟨(monoC true 19 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 58384693)))) (.fork (.fork (leaf 130303739076653) (.fork (leaf 52212482138) (leaf 118208171548823))) (.fork (.fork (leaf 135801968418967) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (leaf 4506031) (.fork (leaf 141303956250817) (leaf 76425118900227)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 16516663028424859803) (leaf 105015642808479))) (.fork (leaf 114912857825423) (.fork (leaf 4473335) (leaf 58399683))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96218744217647) (.fork (leaf 122609976533143) (leaf 85214097530891))) (.fork (leaf 70926621089897) (.fork (leaf 132506789388457) (leaf 119307280507029)))) (.fork (.fork (leaf 458543538941) (.fork (leaf 655) (leaf 53959077))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 4522457) (leaf 56908557))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 133605897822307))) (.fork (leaf 55073325) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 1223161534459014884902752075886))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 6 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 85214231748619))) (.fork (leaf 4506055) (.fork (leaf 16079778123998781467) (leaf 136905372803273)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759))) (.fork (.fork (leaf 473846227747) (leaf 72022508199939)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067245805))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 35737953558581))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54532587) (.fork (leaf 114912858284177) (leaf 138004481663099))) (.fork (leaf 134705007239381) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 132507192074449)) (.fork (leaf 35737416605737) (leaf 16516627844052246619))))) :=
  ⟨⟨⟨(monoC true 10 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 105015105904807) (leaf 62129453998121))) (.fork (.fork (leaf 54494462076) (leaf 4407703)) (.fork (leaf 457066963705) (leaf 645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1183547452611514839355532492894) (.fork (leaf 29140078370853) (leaf 66528440279095))) (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 132507192058031))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 54876693) (leaf 132505178546321))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))) (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 98416693764227)))) (.fork (.fork (leaf 55253571) (.fork (leaf 134702322458677) (leaf 911196408632676376074215096368))) (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 66526426865737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588031) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 639) (leaf 114912455172233))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 19 7 (by decide)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 40134925950983) (leaf 106114751766673))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (leaf 4440557) (.fork (leaf 120407194820635) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 58384685)) (.fork (leaf 72022507970563) (leaf 130304007577645))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 454248047345) (leaf 629))) (.fork (leaf 141303419347153) (.fork (leaf 16228362279233740827) (leaf 138004616012003)))) (.fork (.fork (leaf 4473241) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 445254361817) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 4596271) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 4555235))) (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 599) (leaf 91819355463811))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 85218258313243))) (.fork (leaf 67627280851043) (.fork (leaf 15935627749403353115) (leaf 132506789159081)))) (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 671))) (.fork (.fork (leaf 54122937) (leaf 140204444672231)) (.fork (leaf 473980461859) (leaf 74225826193411))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 139105067180253) (leaf 57731273269289))) (.fork (leaf 455590388467) (.fork (leaf 53582199) (leaf 4456945)))) (.fork (.fork (leaf 470758843163) (.fork (leaf 106114751766697) (leaf 136903762026697))) (.fork (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)) (.fork (leaf 16476099295160590435) (leaf 87421577486363))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 6 (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (leaf 54680061) (.fork (leaf 132505178595473) (leaf 58384669)))) (.fork (.fork (leaf 72018749874179) (.fork (leaf 4407803) (leaf 1119161876109595754168954421316))) (.fork (leaf 56630151028807) (.fork (leaf 55433817) (leaf 41877512257))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 122606218076311) (leaf 57269049))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 4506089)))) (.fork (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 96218744414255)) (.fork (leaf 70927023808625) (leaf 1124119076506712518494186946630))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 7 (by decide)),⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 4522391) (leaf 55827081))) (.fork (leaf 43488321625) (.fork (leaf 1183547452611514839356069757022) (leaf 136905641074869)))) (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))) (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 4489627))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208))) (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 124805778268291)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 55777923) (leaf 66524279119913))) (.fork (leaf 140202699579551) (.fork (leaf 53746059) (leaf 138005152948451))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555265) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (leaf 4473289) (.fork (leaf 16223910910703919227) (leaf 4588013)))) (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 133606032564323))) (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 70927023825007) (leaf 66528037642343))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 42414448713) (leaf 110512261177481))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 80823165411331) (leaf 18143888236557)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 54483429))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 70926889590897) (leaf 4407751))) (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 442032743119) (leaf 4440565))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 466194883345) (leaf 4456897))))) :=
  ⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),⟨(incC true 7 14 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 102814874558491) (leaf 72020360470531))) (.fork (leaf 138004481400955) (.fork (leaf 886434585716887172541300916262) (leaf 51272843340)))) (.fork (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 57252663) (leaf 141304224751857))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111)))) (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 1124119076801887445271303995462) (leaf 66527500509225))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 4473271))) (.fork (leaf 43354087511) (.fork (leaf 440556167885) (leaf 139104933028021)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 4505987) (leaf 4407707)) (.fork (leaf 54893079) (leaf 137997233119339))))) :=
  ⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))) (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4972590)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 141304358969585))) (.fork (leaf 26941189365801) (.fork (leaf 136905775325399) (leaf 16404006515675783203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (leaf 96216999387271) (.fork (leaf 54155709) (leaf 4465183)))) (.fork (.fork (leaf 122610110881991) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 4555249))))) :=
  ⟨⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 16476112489837125755) (leaf 4489709))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 127008962797667)))) (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 4522393)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 132506789388489))))) :=
  ⟨⟨⟨(monoC true 4 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)))) (.fork (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 4473305))) (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 7 14 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 1148880900271092483464258715728) (leaf 4473337)))) (.fork (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 134702859460661))) (.fork (leaf 40266702889) (.fork (leaf 52642485) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 131403384938543) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 443375084243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(incC true 0 1 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 4489645))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 5218508) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 61029808201775))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1218209169838954549289179250796) (.fork (leaf 87421577420827) (leaf 127008827564131))) (.fork (leaf 72019286745091) (.fork (leaf 4440571) (leaf 454113813233)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 625) (leaf 67627817787491))) (.fork (leaf 141303419347177) (.fork (leaf 62126769446957) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 1242968575382764907675556167798) (leaf 127005338443943))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 136904835915945)))) (.fork (.fork (leaf 649) (.fork (leaf 85221748859011) (leaf 30239724216359))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785))))) :=
  ⟨⟨⟨(incC true 9 19 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 72018481422339) (leaf 138005018534011))) (.fork (.fork (leaf 4440501) (leaf 12644987756547)) (.fork (leaf 62125695688749) (leaf 86322064891931))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (leaf 46173003905) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 66528037642313) (leaf 119311441272983))) (.fork (.fork (leaf 53762445) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 99509896421429))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 140203907735783))) (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 47380054034)))) (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 137997098901595))) (.fork (leaf 58384705) (.fork (leaf 130304812884013) (leaf 141304224768237))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 31 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34637770743847) (.fork (leaf 62129454243913) (leaf 633))) (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 66528305913909)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 89619258433539) (leaf 51129505521691)) (.fork (leaf 62129856897071) (leaf 16408563441617887363))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 7129)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 33538661785629))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(limitC h true)⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473333) (.fork (leaf 473711993635) (leaf 138003542139035))) (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 55531042086981)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4456849) (leaf 4506065))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 83022725570691) (leaf 121506572230805))) (.fork (leaf 466329117457) (.fork (leaf 4407807) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 136902151184565)))) (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 57842559) (leaf 141304224768221)) (.fork (leaf 4506053) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 1228109365533442170262822191216))) (.fork (leaf 97318524526761) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656)) (.fork (leaf 54516201) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 130303738617901) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (leaf 4473269) (.fork (leaf 41206341687) (leaf 139103053717661)))) (.fork (.fork (leaf 434381398715) (.fork (leaf 21441080778755) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 113811198713999))) (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (leaf 440421933773) (.fork (leaf 138005018599635) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4473219))) (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 1247920940039696207939779362936)) (.fork (leaf 139105066770555) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (leaf 601) (.fork (leaf 52828443) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 85218258280467) (leaf 460020114175)) (.fork (leaf 673) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 89618989211651))) (.fork (leaf 4506029) (.fork (leaf 96211495673899) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 35737953542185))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 99509627953203) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4424173) (leaf 102815008776219))) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 58384681) (.fork (leaf 72020360486915) (leaf 4489723))) (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))))) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 1178595087991454503742496931932))) (.fork (leaf 110511187370119) (.fork (leaf 132507057856721) (leaf 57285435)))) (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 56367819))) (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 4587983)))))) (.fork (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 96214717030447) (leaf 70927023808577))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 4538779) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (leaf 4424185) (.fork (leaf 58384741) (leaf 4571561)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40132468775) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313))) (.fork (leaf 15940131898786537499) (.fork (leaf 136905372803241) (leaf 136901614280873)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 44535523156041) (leaf 4440533))) (.fork (leaf 4587973) (.fork (leaf 66527500754985) (leaf 55614063))))) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 4424177))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 107211712913411)))) (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 732911281978543932467369525284) (leaf 72022507954179))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 51407077454) (leaf 453979579121)))) (.fork (.fork (leaf 623) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 62125695672361) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 70927023349823))) (.fork (leaf 444985893593) (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319)))) (.fork (.fork (leaf 58203051) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (.fork (leaf 647) (leaf 1183538385630951721292142985310)) (.fork (leaf 55528894341157) (leaf 136905641205941))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 4473267) (leaf 4530727))) (.fork (leaf 140203907735727) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 127008828317795))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 57105189))) (.fork (.fork (leaf 131403384741935) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 15940171481205268579)))))) (.fork (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (leaf 443643552467) (.fork (leaf 124805644050563) (leaf 58022805)))) (.fork (.fork (leaf 96214716899371) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 128106594902153) (leaf 4588017)) (.fork (leaf 132503030833297) (leaf 4432411))))) (.fork (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 137997098901619) (leaf 58384693)))) (.fork (.fork (leaf 130303739076653) (.fork (leaf 52212482138) (leaf 118208171548823))) (.fork (.fork (leaf 135801968418967) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (leaf 4506031) (.fork (leaf 141303956250817) (leaf 76425118900227)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 16516663028424859803) (leaf 105015642808479))) (.fork (leaf 114912857825423) (.fork (leaf 4473335) (leaf 58399683))))) (.fork (.fork (.fork (leaf 96218744217647) (.fork (leaf 122609976533143) (leaf 85214097530891))) (.fork (leaf 70926621089897) (.fork (leaf 132506789388457) (leaf 119307280507029)))) (.fork (.fork (leaf 458543538941) (.fork (leaf 655) (leaf 53959077))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 4522457) (leaf 56908557)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 133605897822307))) (.fork (leaf 55073325) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4555201))) (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 1223161534459014884902752075886))))) (.fork (.fork (.fork (leaf 105015105871919) (.fork (leaf 4432411) (leaf 85214231748619))) (.fork (leaf 4506055) (.fork (leaf 16079778123998781467) (leaf 136905372803273)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759))) (.fork (.fork (leaf 473846227747) (leaf 72022508199939)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067245805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 35737953558581))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 54532587) (.fork (leaf 114912858284177) (leaf 138004481663099))) (.fork (leaf 134705007239381) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 132507192074449)) (.fork (leaf 35737416605737) (leaf 16516627844052246619)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 105015105904807) (leaf 62129453998121))) (.fork (.fork (leaf 54494462076) (leaf 4407703)) (.fork (leaf 457066963705) (leaf 645))))) (.fork (.fork (.fork (leaf 1183547452611514839355532492894) (.fork (leaf 29140078370853) (leaf 66528440279095))) (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 132507192058031))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 54876693) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))) (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 98416693764227)))) (.fork (.fork (leaf 55253571) (.fork (leaf 134702322458677) (leaf 911196408632676376074215096368))) (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 4588031) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 639) (leaf 114912455172233)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 40134925950983) (leaf 106114751766673))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (leaf 4440557) (.fork (leaf 120407194820635) (leaf 4407743))) (.fork (.fork (leaf 46843117578) (leaf 58384685)) (.fork (leaf 72022507970563) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 454248047345) (leaf 629))) (.fork (leaf 141303419347153) (.fork (leaf 16228362279233740827) (leaf 138004616012003)))) (.fork (.fork (leaf 4473241) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 445254361817) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 4596271) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 4555235))) (.fork (.fork (leaf 4571537) (leaf 452368769771)) (.fork (leaf 599) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 85218258313243))) (.fork (leaf 67627280851043) (.fork (leaf 15935627749403353115) (leaf 132506789159081)))) (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 671))) (.fork (.fork (leaf 54122937) (leaf 140204444672231)) (.fork (leaf 473980461859) (leaf 74225826193411))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 139105067180253) (leaf 57731273269289))) (.fork (leaf 455590388467) (.fork (leaf 53582199) (leaf 4456945)))) (.fork (.fork (leaf 470758843163) (.fork (leaf 106114751766697) (leaf 136903762026697))) (.fork (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)) (.fork (leaf 16476099295160590435) (leaf 87421577486363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (leaf 54680061) (.fork (leaf 132505178595473) (leaf 58384669)))) (.fork (.fork (leaf 72018749874179) (.fork (leaf 4407803) (leaf 1119161876109595754168954421316))) (.fork (leaf 56630151028807) (.fork (leaf 55433817) (leaf 41877512257))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 122606218076311) (leaf 57269049))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 4506089)))) (.fork (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 96218744414255)) (.fork (leaf 70927023808625) (leaf 1124119076506712518494186946630)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 4522391) (leaf 55827081))) (.fork (leaf 43488321625) (.fork (leaf 1183547452611514839356069757022) (leaf 136905641074869)))) (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))) (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 4489627))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 467805692693)) (.fork (leaf 141304358969537) (leaf 62129722466349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208))) (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 124805778268291)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 55777923) (leaf 66524279119913))) (.fork (leaf 140202699579551) (.fork (leaf 53746059) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 4555265) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (leaf 4473289) (.fork (leaf 16223910910703919227) (leaf 4588013)))) (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 133606032564323))) (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 70927023825007) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 42414448713) (leaf 110512261177481))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 80823165411331) (leaf 18143888236557)))) (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 124802288148579)) (.fork (leaf 133) (leaf 54483429))))) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 70926889590897) (leaf 4407751))) (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 106115288703145)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 442032743119) (leaf 4440565))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 466194883345) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4424081) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 102814874558491) (leaf 72020360470531))) (.fork (leaf 138004481400955) (.fork (leaf 886434585716887172541300916262) (leaf 51272843340)))) (.fork (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 57252663) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111)))) (.fork (.fork (leaf 54319569) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 1124119076801887445271303995462) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 4473271))) (.fork (leaf 43354087511) (.fork (leaf 440556167885) (leaf 139104933028021)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 4505987) (leaf 4407707)) (.fork (leaf 54893079) (leaf 137997233119339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))) (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4972590)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 141304358969585))) (.fork (leaf 26941189365801) (.fork (leaf 136905775325399) (leaf 16404006515675783203))))) (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679))) (.fork (leaf 96216999387271) (.fork (leaf 54155709) (leaf 4465183)))) (.fork (.fork (leaf 122610110881991) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)) (.fork (leaf 66524816023605) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 16476112489837125755) (leaf 4489709))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 127008962797667)))) (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 4522393)))) (.fork (.fork (leaf 124801482776643) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)))) (.fork (.fork (leaf 39058595863) (.fork (leaf 762606125262424593148619816980) (leaf 4473305))) (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (leaf 451026428647) (.fork (leaf 1148880900271092483464258715728) (leaf 4473337)))) (.fork (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 58384753) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 134702859460661))) (.fork (leaf 40266702889) (.fork (leaf 52642485) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 131403384938543) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 35738356146207) (leaf 443375084243))))) (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 4489645))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (leaf 5218508) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 61029808201775)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1218209169838954549289179250796) (.fork (leaf 87421577420827) (leaf 127008827564131))) (.fork (leaf 72019286745091) (.fork (leaf 4440571) (leaf 454113813233)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 625) (leaf 67627817787491))) (.fork (leaf 141303419347177) (.fork (leaf 62126769446957) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 1242968575382764907675556167798) (leaf 127005338443943))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 136904835915945)))) (.fork (.fork (leaf 649) (.fork (leaf 85221748859011) (leaf 30239724216359))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 72018481422339) (leaf 138005018534011))) (.fork (.fork (leaf 4440501) (leaf 12644987756547)) (.fork (leaf 62125695688749) (leaf 86322064891931))))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (leaf 46173003905) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 66528037642313) (leaf 119311441272983))) (.fork (.fork (leaf 53762445) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 99509896421429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 140203907735783))) (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 47380054034)))) (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 137997098901595))) (.fork (leaf 58384705) (.fork (leaf 130304812884013) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 34637770743847) (.fork (leaf 62129454243913) (leaf 633))) (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 66528305913909)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 89619258433539) (leaf 51129505521691)) (.fork (leaf 62129856897071) (leaf 16408563441617887363)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 7129)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 1262776220732490710621275799678) (leaf 85218258296859))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 4473333) (.fork (leaf 473711993635) (leaf 138003542139035))) (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 55531042086981)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4456849) (leaf 4506065))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,120139825651606370488345,868114404225655702935146562,65212574134726567180014444449887,955101107435453978611818,3961659608259595000986059673708,958347734392426859696237,1611688953327247546187051329411645689663607,14383355602767992,65224772192703983350294616576142,127596536630518583445,116292382422731106390166,8451416384296620163979120793,8451416384296690532723298459,559878120757257931113495510918467771,65212629745314269452956480934083,147384471758,127596536630519107797,8212023098997335974059544791,3822993396831870252159535780056,4476666848432160529054060122329,4476647504438383016675815592154,36775956699,38923702492,40534511837,44830003422,45366939871,49125495008,51273240801,51810177250,52884050147,53420986596,53957923045,55568732390,56105668839,57179541736,57716478185,58253414634,59327287531,59864223980,62548906221,64159715566,64696652015,66307461360,66844397809,68992143602,170744811763,968393193505261845844212,971639856491031745892597,1901354979575,1907260625144,127989809984170758394,15624128417435909,15575371702440198,1038482444534174224814345,8451416384314775299976958245,303476245283290184458277162,955101557795416715661611,35977850630873488849076213317991452792426813,1761687081278,65232436786385990002377797505347,120541450565,120540664135,122688147785,146312696138,150605435211,148996395340,145238757709,147384996175,149531693392,955102134256169019085137,162678575442,54766539091,297762730938119461884599640019138285909,114098213207,65205003841244140372122434376027,118260847290719539549,121467608145554379107,117432083801528930674,4377205961605675264886958593551009681800,252573684006177816238196290913606439305,546983182623868309905470747962347914,8153984033592630577723019661,106551312390378831843726,148461097359,146850484624,150606221713,1840079802770,4511460428695014610265973698532470788514,959924146214113622600290724,7986186840696837308202193317,8092572312822924675576336809,8119168680854446517419872682,3644632100508856551023087980971,328339924373105307060460657119346495916,15324652449206704,1797660381619,1803565961652,15320253865824693,1031704150026294503215544,145237709244,1798198038974,1798735696324,150605697477,148997968326,126769088193474859464,567164715057864448183450861143331275,1846523040204,1852427899342,121503641340619854287,1834710438352,15478992077165011,1028742545615871454319062,1025495918658898573234647,1022249291701925692150232,15223485031092699,25151980588367353846827924534792668,14682453367886302,14682447462109665,145239020002,281811021314183953288591506789509632483,337644682622688423273093138116352283108,121467801659600867813,15474204284391910,15421421283807719,125940452402005905900,148459786733,123125328636371276270,69235813989854400959545846600176,119089606531404501489,126764729727234609650,38682501290526603175637321275183071092642296,4721985020816235739213540194724495856124,8615853883493552393694056959]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 10628943607235371251960875388607641286122663599541271763694793062647320990181310576553972787423240137203178126509468455560032188798278461703268721763746626449693754668076861845210035207557034563831262019846932414397368388463618821000538346346827020294033754491073959520812942057597664916579352938217753210014998743510899606839160046265118033120678165171464502306393828668323316232962120411515522040254908728354966009725379033299908385915257814893075926974223419006769137332459291040746668139656799456049654276136110421843941849892653812792335392879078289186800692178256150782420453486539558541563221866862775231519114257044437014849177651292561546905367823429253782818489392909983113665023257648917624375067062302048107291393426421330269141740616358998598947016165187359825020184386102183978977625158334334916705646296270079814935091303995768374090694636924113352939573395649125609362998555077562584597638733112148208042882068003077921957849775016829178343210444816652727887241886342579937789434212947074093065278443185600603049201627735343787504175662904225852029527584776995808574677076613589949672662184481132895867936965936540031556591989084774966251274782792824324867197337601915911290015508945528827543909233898461926167044419048903626104568055734525155146230276583512821591810149076853150779324445560683047531840468565040579691700961351780862217566672254798418158952521294350697777880029368200833937064219825189686279336397943388186087299973865541310236127947204388471444030419160340123535971572836013248018453518505652070340360964934294323246883832843759533620144132779832444032960910346991806256347428339798540670461719842848065362218632360096776552889142330612564777061194323316981536164087713598939530926473736927475627116813255539607227631130005141127204290433238180843066598134620998518564710240032971109581608365983135969594266210559462635957597849960451254758545196640421637553381406498126580456611009758512713323792623789012222496823902153558215194804615971192835025570609645154298806656075030867369727898393397383734851193921324633301233984325630989179252011961409642514941163508275186183539678961665002099950886958481811274602209086889603761025632510142577541785802393755127371830347605330537527678271283284287449121428980700952701248991962869331639115470281961429389163531291319441332908950337536747896652163919759145101373100935512055221835022746550549268925567739661535483982441728582402226129867844820069977287084696931737191081808244667076793717887514166683202589236528478871020082248836168771568007204517490696763182913452062300025167927764741693426107647976022180661405938588096667687458153045945177641910080178727424841230184662435445293381711634726627199374552072939394353286632141918846791429689631561571427250737928648243394057598177482412968052699452388804227699462083765016321421541295632795052631008693955322702672886057983220704427582002936371742084593251851196082158060608416509136477676796960821655857839172134901639311900195208247603791540551570653729047829082907504332122927107227812221150292277273647514155152450042409704185047179790667185471434712911981729981403923002857337750140458681871699486541057754787997860288641885631718900361934145115244186489812259840388003971580731488736055478524339470103707053500111232607118932593243969526680697944981233387354763143666641495492393104610142323750)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [567179788214572678761046820105851400,147386044937,148995609098,122688934411,15025548778312206,148458738211,122296565148254540327,127161046494980149811,1051739115552189626389044,8398524109233535368553402933,65661221013495391442298002838071,126372767029025149496,8371927150906203168004215353,66750630008731279147534376866363,128386126751916298824,1041729071504341245629007,121503834854666342993,126764681347112178258,123918058929422537300,4971874301383395579727426818645,8451413137669733559842214486,121936281575574475351,150607008344,303082807363423605350829432214898610788,285804384960600707011213509683399037544,36347989618887512621907166960292457,69235813985132034476676201386603,1870148244079,285804709538530755002259443106017907312,15122317612913265,70581075010332608579074835452537,15623750214062716,271179793743935201531046476141237637764,145237971590,35536663516926800410117125085893255,120674974606304744073,69235813991036703948119510979214,4736615763168766612058005986942802563728,120540926609,65443336313468968690506807743123,36347989611633514874268631266464405,135576195736,69235818830280045900932190638749,549169008486529847832570688017601192,147387617961,14590089022247594,43893531317140859200334999466349228,297767761025218769955777777254577214129,15623756119839410,121900248380509000371,4736713942984869075854294350433337348788,54762345141,4446932103659464068746516370103,82949852973047826185738552011429001487106198213305,76006292801014731719675900597689718104484476097212,9278111914186368618124499584678938260579685055,334986226591506927531424716490396046017,148457951950,14827588903342809,534384122227818504825750915727332069,546815377375663098038447621875536615,36348613544294975356125141701497577,1038482426519775446143726,36347989618887512621907166960292592,24015571421208787734643801228251894,7962950731998134565216293626,1798197318395,122296560900822831868,576495316749756603471949587488772880,34400759437766595860423767918940968,1845984662314,1038482372476579113145131,196739374185455023465907422772568724268,1845986104109,4480842665438900555828044654406409491248,1857798705969,1031663868564554741027637,271180036934751020713509114522490377016,244597423456874819511891398246761239353,1031694024579704590013244,188762951406608727174109169737261257533,133425566526,546983421019207777721798726747525951,36843219267795362675362925625846749343093583,65442727014413161053036656825170,212692057483966287548131021742082003797,7932994252207748413214790486,8451637450077511537241461594,14836409692427099,200236474558579816371931846038268112725506325451617,8207659807779973084289296443001086775107261285,8207659807780135383183833690955486638293357415,1047162827177465469581827173991366969438206162213299855859441577901701389820663478800127726466,311059554541992192645243296406311113607,4437086614293784211702045217708,3424327944299824030813633108672352443518297032926200313557908273075136,4833217762395335503453115126721,65442698000193490301936463877061,961890536075294134080458,4991683760158820886944415486923,8507248037779784481425691600,546977953565142368459189574061626321,111273696887646986539987,550709520772058891381673833783202778,955112204304935819514844,534164927535327682707506666588443613,128386078372599272415,550709520781730297938590867180852201,550612703976809273474968589871191020,106551312390378831844333,550547330839214691113411716919170045,67037232481265868579897861051391]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16039660103335089058589202921254635747424137191601785851930276633916021753728157428274931894717756780505673195607507528807933327871904883567256729288769470672247079380438183868730861709061728200053610108523022967313566941437559408217177368253280444274902751697496877737559804955639678556623068365294669442406052318385963953567786602626384732291725691634771664578013802324079860819621357808507677659295861616829303189044197211361953386238622253169886539951274977089412312709088634776797951277944799388692383957049904737758647344589285324735603275006529142819242451581800747607106089890645545383817424655185648730054770788146693703928896714080245834010443369681207200241152538865186919599827859769422604161407450402748175084775472585799600205795923416575460500179384713908722009661266565781227910223764952964496200882098406187722696796589325794713618061503492646964828325493452990861816375885629278775065304959567515658146181343306355960812440633042362231698787702107695244588303129640314995410775555684092553120309973321224885099309066134875889423254823736541715097095005012860562690706111377801935391661485904407314138371395257248247911751000694233911616544969916778113974483729754275376819063956402094200618802672466943792679077575239372364172958906688276277453219096031351382060652289336137798508823501384192835865137424680061844268628605554029717188174452314163330703746043236029256385129365468118697915018518064093558291377038514170137850989077114188636691795180690185214272381850821775132002894163859834101951551418188861724598639085287041368071511212363646424223823626466887569799289119678430562666687112102851005506234126197632327855596666682610250288429638790492193436352983849746552484581248373322709081827276456574031962501979750863239584088397506924800021190004759627365173940249859194838224048419865624706915447495351842963069239487716556373948121589434531570956048024038369126294336204939961770358817395567135159862764476599005613318819807516722532640844900521994014419256777401298443361416009482174175684282497402399715980359180214505873428286203698461099535204867844448804488758683132704801178117126168836830380808416747059086074474549020125072690537668786999576931742693047737994214016899916258793346170418406376288944155738624824518609201185917413179307755744713182646966089174648072734313536064835448191883956175779168445210659042793486243261724872065461563898427108134918219128708001812190608603216258196520829521127015039770573324606034540392058515865864171062005335565051769288551176766971750525795524665484325956913136696401888743573588438509264868721818186570694943486324860415199027369459185037119622833301460598966169163840218839690740735362725889156897691293708494549106965370274368228509701900792753441900538343186346710475359289655610027822714655927552589350617969901754135975542965637011552633930045923473674384370112562619214395183417934344229561827736864144854568646989869030767581699746524167156724525622470293751424963089922691557718602874708442323658200873317302426901120012694122495005802445761752297083277285342579284388772420928685547678914475321502906118067316817040301165065511306780040204239083959188816184994594829755079304602515195440888712847682521206024751770917185775685878093281701602332989816721669211151375539434400971946294996483907322590902195538166229155710968)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4575714142308998702820921644062,147385455647,550710154616701818610208648930104366,2177967339659789561440058879420840522781746,4337971620718603565688125330483,274454940333379726998606911,37971137029051781328765050830296128,220668398865741643899659466704970716233,123918058931033347147,4912455596463784758257938601036,36348613544293647100473241506714702,303467979844908465599124563,69235813991036703948121926898772,36707106315185336401799707909220693868385365,8451637449356935600889205846,36347989608005851935651821093950551,4199311454362698736779508880472,2931588308253025844315112641626,297762730898501753850008627334842192987,40891873363221060489675868710016093,34400759437766595860423767918646366,36348603640773775629367404450026591,36997413008230420575052420924675168,36347989618887069809970804823987297,24015403004543931401038843736167522,36348613544294975356118541141578852,25962752096817538778953089885312101,36348613544294089912409603643020390,25962742118342495460176383590798439,3961659608259324778411347678313,4516285764802221305012859180138,4595523601084369933857034867820,3644650234838908665829292250222,5070913132336882697309109884015,3644650234838872628229737813104,3644650234838908665822849799281,4674761435005335321266385851507,4991683760158784831759117456500,4991683760158820886948710454389,288462110706147077643479683010251002998,4516285765982939033117445461112,4516266421989107470946063881337,4516285765982812925730270483578,4654951976229964090230274462843,4654951976229946064833425904765,4833217762395335503453114078335,3961620920271913868842934473857,3961659608259595000986596545666,3961659608259595000986596676739,4575714140242945341170752361604,4912455596463820795857493038213,4912455596463820787054957565062,4912455596463820795857494086791,4912455596463820795851050587272,27585275498158020602459598824805513,10125714474249002219938788087332641783094023306,24442929023264137740714336674593275479185659019,1774036620429,1810011362446,1810548298895,1834173502608,1894310384785,5486784809631421341623958738066,44785719597174923942692205560665235,44461201043516497215909049540088980,44947978874004137306083783570953365,44461379309302662587322272380753046,45434994447018386152554990564086935,44461557650050641426996599906440344,372204610532911740553959383720701826201,38803181887362579871762539768573828396356762,578212002633638396551788109022762139,578212081861802091551879200240178332,4736722380576216223084564762222084166813,38803245693227757678421519636638503999542430,146312959135,5397653126802873961831221793953,44217812128272677170821682524656803,44217990394058842542234905365320869,44218069622222537542325996582737063,44218049870799285927118155486925993,44218168734806821381909232891008171,145236923564,145238234285,145238496430,145239282863,145240069296,43893293574614250444038526504080562,359574185521410097615783656898723419316,43893650181148394655126076870431926,359576944572955039761373216648038552760,5556109451831402637018309694650,147386569915,147387094204,147387552957,5437267208060006130627993769151,44542588175880964269109152603313345,44542568424457712653901311507502275,148458935492,148459656389,148459721926,148460049607,148460836040,148461032649,5476881289317138299424765744331,44867027501375695995801217406473421,44867086978116139380684467528078543,148998231248,148998493393,45029346254945352744076045538366675,547221897164575450549104420306556116,125539552712201344214,126332283006326478039,69235813992955435547764557419738,4540659061064159571798354613961245168860,4540659385582713230815377207475971396830,123125328637445149920,127989809983096886497,8615846824533484254498002146,119053577582696928485,123125280256248845543,302755973179337126349226649139634902944589124842,4569902563749258209527772259559502091500,4569903050527088698053306149831591433454,4599146553212187335782723795429848356080,124710789224084608241,125539504332078912755,4586521565243464228630873813984763254006,125539552713275217144,4601143073207005451210001295472451392763,127989761602974455039,119053577583770801409,119089610778836276483,536106255205041478798066194369844485,7991968198422224904444122375,543245722803021975134784728443491594,120711007801370219789,543652193074331871110774166021543183,36707063117466211323382298278714298566022417,3049092192575986951805936803254530428998931,4476666850645913948481252332821,4476665639506340921022762554647,38620203875945421084130091742369049,34401264526975211570229864595395867,34401264526975211570229864594412829,34400789154372610601545474997753119,38782482959815263049621658670044449,38782453216613175334817897112245539,38782482959815263049639263740990757,40080557174451331428278888808518950,36186334530543126292360011998663976,36348613544294975410179333151954218,36835133924360283479665662222243116,40729594281769365617581106336044334,25962128096456232452716146101065008,25962752021863695240988312292726066,25962752021863695186934120842270004,25962752021862809743218582783792438,1611646414137130074417645222943598145803576,36835133924361464179372770690438458,40729594281769217737377141439010107,40729564567581497429406656335910205,32940752769725387986456499514873151,2221506862569480368939064468023699483399489,3049097510704993905522597597623754572600643,2983763296256173720537629672996855076001093,38803229741518084215638617454737763683702089,2967408469316297797656129390274429104002380,362234994638955640049776236956856423759,2967429742643968674291387691840130201851218,2967429742644047912125308513112351477241173,2967432401262328468139465179081774431311192,2989207814126987973786964487987984642774363,138254397739697641926022815007287678303,1132582020774673485057561870645615002916193,536268514478243915729428002826720628,536268841294414287069820576195515768,15659832777078005272823424329454974,269850890078505622205132797574035641727,34400878286055439148925267734697344,4393631044447306821267556670860109387151,1309459793997153242373035178660898487217456448586914632422233500,69909253375505328485190044751264,40891873363218994400296418521290145,271177440578341782070598846770808886691,11245428567980757497883154739335336227270195192095774168788301354417,69691375927705657841269740213683,271180036964486970131713954655714940340,36717958135058180939997851072560095790470581,2480469027766966647528702987399342315688063051863481,65442649639618210278676862440903,29856826158901496777631729706243528,81963795899049060263582316836150626851599763541182996311446987,10005346179083137239206825704513470441249777844325100295629,1200322533848503397653905543565075848527577961305216465,568949567110239497726448377653204434,2496545545777606579628943520559221428904278309836243,2554350861391875654152300898329884454935702467024350,565379863012743101186143503030162911,567164715056655078543100153860986337,961889959614541830657506,121467608145554380259,4601143073207005451210001302069521159652,4601143073197098295116248308012542858725,11316185263945766928602765478896869209039202590107974195793990096361,69909257002875334939249959605739,8615847119681389467405227500,15300377835677097757790322127439458017127036295239905625691126834184958149855269459455]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 73909846345792690232493514793529341234912077699570485462923977678108222072441622042020129468970946323502811958741983690118919912295743158286459302580257919099662786922456144836084104708186553152337714834543421973270133803882212057338431744559590923316107936302795979581938590530618733020741167116496232091163099549891228950926711813773310036741251888050806758831578793146361713880636553581204454247529733432173427176175386784192725063914485602125833341080237419188096895470332352033321390645445095081202193771662103948292633726035708494256023108982492841269173634580093065430806919561498568792262112742999142432377596132743340372563351463393177304831856527331926788709865449738836931393285417762401616534884614842967662206314924577703894982145732745551766480989904358451670413920791040716731281606021357377181894143192508711032299049640234218057424215305257394309387657984432210475056609824648276570490038774670526132008369444848335796798044332617198877855876701919233234181580269452214363220676992697413990870055052941405538373679270267984280185531957403387302060014248540230885417559315959397033771816593166608422050123046780455201398123837270537537268192691058795808578486099527821985166704970681405566136430883393515588924653408554188238712171219568137873882106605769219225156946296457464799531196758171062653722438433477521939072828751207482207831216903897124050622239793336588740716944107519443993031445510728282922217876282565338371564891421868433534254135688586362631365828036287758162992561653317881007021977258616370473134246589250926269862228553932963656196173687791004831727633514095663454939220677815899995647284847622912113861222810086700602217762800807355065831886151444181162382092925218890977139188983281517413849290767922652880125690795625660692080168404077741388530398863241439424999967530932846258205535148709833976940484699184253263484510013517940705530816495298335359092310507634533813488491819407786336360143344561523401851344728442275516501893468403501638258444565059155721827918786846882946585064383406129850131955353670094975845247978700681884027393393937786860891990108991324372532838144960541984364928304480221607161129395643023765481591308921308609031727349253209484768441157472808026108777848514617730742947159392784518654125235826229675539518411255757136390056490295958572554088770891831672458070546589955474636781206365084926682938993999449409234795512412065924469723502929336057739607617641601982607683451579714637090572411253371277420971397614096726820885299844965523404318832667930933992169726240837414348709090018511824509397943047027153457325711161998387680449940899586178964952763138868243586770583212380271727295525840574312982220820657848199369680043726665232801650768252273454314075430212751030480597428109452529570768061825244879647343562043791794324028814874962629593499060484923448853088452946029831782081844541332343962619361099438996007280362930682619402709558359007019402896141051484874444038815580238933485331966806797356094352394227060137112396284055299912314848943715284846883313962536507811114667517486171752350790779460197340256623309544549009591347889457544845502106059101999666629111669643102902672501331427173374825776183115450868495447734555550936103367132401974171158917519288993551171379135770824625455964206444260637690460037690808498146773183657473140465796190729327890510168152027080809849942462461127975100258088097314556234774455406408704044189845379790095358394895512950912980754162548601100930106921426295805843379724951272368697817543559314805636094484839988030175129404610665474501208109604010587016855644596277526213245365610942199493028245533370487261286995496433945532522609902284068420456642343439232956946677296071860576151385345903266)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [27720770232101146870249676767686378361250549627505336013559175952991098370,38803229740869007490613434010052008860882435,36711272116779049321689354387828051072357901,29856974733472189069246165476152847,561418633033109516276544772331640339,4481356459755930396146737506885061154332,35977481770104668449321094406041303607514655,8534839054684247048303482403,536331471165347983835383558224057893,37687085636603746621322111779162182551442988,4722649634814009722271933780220228703790,1393962083591657975272665940582864705295920,359576782283967649014792691971842217548,124842521912769625554589486555354666516321781158996668488438823639082822334415604719654643,212686864563100137711684613937781184244,3644632099475280368362979759861,281815159470450015470008697354968143606,44866611522087620568610942036580088,297767842768886324823196557418796848889,8425041082045989695397926650,44217574414771062262949809348253436,8424816769656296485252339454,8478009210553350222332925697,1404068271352912988642857133700712172144153289075869248571676425,11390232969025203239376794361673242677459732321499877292121956390673,4601143073197098299838614790882188072722,36997413008231601166673140751898400,1041729107541934894618401,69909257002875335211928843458342,2415424210763712664900197061250953437433021700609832,294817087559744044396636871868980779003093817149,576495772315336434556851234006439742,8507248038050141200851736387,84777220679661965473161648715970166599701682558790,124710692467061364553,124710595710038120266,567245862637950685594807562069448524,8369173125208409307160057681,21268923138627950267276329494016416511377334763762227030,84777220636105822507281525392658216848435351492439,11419244798079607619054818774003908577789777753,38067225435891838160488710591369944214869852,1390409297976700975280075335678471574458458338574449965279582054,68560266232704719419555097450344,20718713074174025600613642696505037053924155422077458291,4677450348870318467740678905837886707573,308768000409546273543840592496211931698878584697,69909260629505039838295317288828,20721134418483522757126397778692997161811762247712741247,36348613544293647100473243922864000,10750195229504924530900638385899874640948467589,172547489307597424231909126675260029276373219897132839409545,4736716538915394298952778425544968345482,313863236119338500108768643247173838238444492683,38313316854436075019361622931756327410079630,787115726131529404808891771957184076710589548220520076432119995475700848537,38803245692984348953718776105847593370556316,37484279970400741530523988909987742,43893660031469478900555529853540256,28383364861088575047483895873959835483188989966679561553640167780030453666,28383364847921726373690206106180042736298519237621318120388016147408197540,28383364861085762832259854443419796196757323277483205045456655054197069733,570911811031785120832488057880516520,297762730898504172587145648315885950889,570911811031784087796805531636144044,3169280043742926342063968491489,2529139779464250348777277230460216423417827205158894,37731153544924098592859623438953227929244033681898603341674601065268801443380893088396847249769224881784003598322,308767993747304982130311690074773544379580520435,96058703043710121700033100367842296893248729826855446219357715739809781,94845505443688342909273084688926413512935058327841120457708053278595062,129130303393258914880136229839600381546818515260631461332602191763631025115662053716126372813789399411039770623]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 407574836342992208055482525232889404914274045443011348867296127312438892152317365260361280448361901824039746657753446262954954290160889817670136121741460777582262015613016529767234412029785555501746984673791799133067323644923955120322270758105585370862612151045942749845174393459521044293882952279729605312615114364269324123681571640959061772861104188457557547847959696056766057369707566336757707656366288181838085055954283844246260671308334236827293687375486972996144315885082246056554407709149638175690681814877353848486104691719897393864054581828367457391239324224187378762603718865253092482724499353727365290772760680332670433580435212797100034438034296513191179160041945702494829928322353474611108034089244934938050461914904851084169064266278757272161947167880148407911000918818446231451723150475688824104087692340991463129000866385333124640752281714334272326757578431669367174108441771702017204732275725485067595283955027465436560357452106684414283754983486783450552966660400568246138436398998234815662587500086384030727944417357717632965440245500296526868542966943640057280838153942569311761175821752877259275886333826550472261255122033358398967146471163473397809821195567099117261833598598979416234799495318245229106350175158721850558920272089365171005922291061723315182148774735540849036747982045620872162799244788221828042824038684220934685476574349712917292461694226605960879800955636934506191082804327434728417966704435662793164183536943946850449893510118044301757862362999439952764141316379070090106288816693907655358810908167433543030592716064366263951244285552995664860362116249046125736622325215000934445128353106394631183904621110617174751383658857060258598437560467400434392766778843542638439381264679321547131722518059620156304180386711401821070614349899178954043778973693191642550140085055585621090822188502812274109300814611173822974657553021444872198819399295458103092041535682606033544859473368278644553552870382173318220133234092663906082999272897944688451622131120910211122755993791976597623211028018451651973228235349063245412238946563199643956301110572700716164554676618763343503061930660679360398027467249523738386102093156014081732257503084875610421448510251502618341167254302926714532205017212498151686831485846129925920070330054933473638712535387673653509333667780443220009438267537921006875593735896809215263395410251533561754080120506514668887642355188665477286777769128580428738225651798593967881040934227236638160242760500808790374023269027632147823242837706887078825824475875595423458084767536586364859104410124534427224068149566378705837329597464885379772759579039662688455235937874715872108353935819204608027890257490211358874072995847600035395541781931550592593444299546715490112858782287419800768975760872484247108516418026956021163608291617138778010008675661193113526111548165287566825122460896154598689954455999127298040756924707713811789270902586046046269622055334234506201186663653306977278862770250421055640214044952412618931282140651439748574297541375985356379750738699447443101784860386804255511395831120186617221542037134850539292985148)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [308767993746788348563173283166756557345744066666,70000401249177130467260633828671913994379898090732876970087647041410731639581030851829600548701706373,3971621166606895749334604191878,2529139779486028420260217292122462694103819076343948,8207659807779973084289296443145208560789887117,4736718648513749867438674265843366762641,2529139779496917456001687322953585829446815011936404,154937015138809254694170919531910883788521989445786,36347989610424589072672802137446655,196734100451948944288804873913742072065,2601949181111749847287841209611016479100214856187707767299813703162123,5476898216344900457462587726094,38803229740544459223974146615461553366276455,281815159004980933183323050761953778033,9501211930951250987515362522512777601813846510,1132593320186272553234864095211168809392628,317618740827749517847076151343322163489970473024101198138463492605,562238001002730408203822443903963739611180499406274162118111227954176464962484519783477216717869705959934,84777220636105822507281525392658216848439914895871]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 943231159692734112953294511428730365137782255408238012533843464560773326481165767031116868410326252640169033812813550825993909968332241584737851465680364920836291064919322176553943688574171100451475921056513941437222094205682277970238297240292233423930911780093132583641786205118773046782729004614722241256405244024767341891812719798856905886044642670898983261145335120403089451158715836594488260033338027332327454760654935109945992732596110196463095594195380212441151996938800233741480179042036284542158506841185879351783715548633184380873121863911436540808251938499203176411657888414824159849635518667819180363606833229945139237820433229254020298499099946997721990343643682163425017215589952337879005931282272936850463891400078924023452722549404210028476929896774879554509479492475066749378339324276487805745404236343452115001134523712469424332171205813319390471710658893928435120814232632514943762167332556401415080472022988574720439642959874574453240196357976818912536485052115161107422643452223820820560848109720289564414554964600448001585223843188471138665332256107534477371575435875820436033351261496185959784793696674084783071096793078903087921009788830738685943921418556128320733807486499757527385825005716818200358146970763273704327922009751443429069279011752523677994199754141539633326164508377524104803174746039765176564837366677655444563333969738955974468889188920680529217224095568248680592054273881706079614054015533595791289560691910886985623469112769953938445061510372005752174757947920540220334158722431320180330344436125554893447233145827045046625685265598870008297729680993975944443730670123545588112252303720504102618361666338269622001819045818677099528513903951834688661412401680632770731585429252800742092547623128372611199474704123203089803702101650229895104461456125575119941960554474203035316736239408158551122463810720675528761847545296429035209097624353559329049042182047892554135010238710840739746959927557102688466176481941768101477817753390701857239919209508480349338572934074859221913724740158085821897184633629948664791019327622643345003845257444749460211426144667116642745264168844825325530991192553081450794604565195183094500157769004689796634637164415472832809523068480701648826300230456126641515026962869144682147754696426628816814933113988214276677604360087783674591588592993548122423076362860812806101547151284011177525723820618566282604184064493763999967137158983744765993218562831374045115046648819590087903306289951125886241026076671037529232252754141268418799376466905750704073231308012797655680598830521235430156376299116752735353318023896753871746113580976978006577372501095344067733732154665170194546641522536680698626607049432117414258667264004014916616197670339062971706432731554767137210442960099479003981660217835418756957668278702234659196125568220932801780688292847292804866687661625383749561308460893694582941161723312000959946156548510624630602596513630661086946207412445963768060)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [88065599320100354073239816266269853642665763117568,96083462662540210616812494266969698792282879019247141701452442911513097,1390409297976704263747962311004160025315476594189268713268681243,4480842665438900555828044654406409493020,7880733741073656192465738269,120309333018770789116161411038318926368,985574720703768204152118810611526589094433,65442650848543003074790019930661,291119349327285688964126331932235635264,362234994718233369408034506071582579266,8151539913789796376506341957,2967429076082324603288062675563905038326343,8609084113712498059213715764769947221540739661,34400957528725801172453352184945261,36961719940942547579719245601103688176343663,536331471165347834514038716812335731,64551335232726871148100455602806,128285187791122649653810645145770760830,123125231877737224844,8451637450077722649916709546,24015403003335005581428613681814188,69235817621356081910089396624053,70580937397474190655024633322171,2221485593785732865226311513789399848196797,2221485593217756065636497792787388205636286,8533844848983805534307719873,1427333270139088012409233251116060234999889925875507173237627589,70580937397621764607614309735115,271177359656683338692977124710313368268,32453915510864815857366645963201232,7879800040531506121725287121,7879800040531506121725287125,896850608443695929128873394165444368976815542605338932625924594394,169727697506921461006667638066516679082654562639476011670243,70525527829329400624911123579345388131794134244070,364887933359519907732695522460077660903,36707051152872786129261914940029185812437736,25962752021862662169265993644677879,4391782523769368449924198087377937341188,1040427758363174524988362951863958410125142830581281998351581354514304069919268077751317626226669453309826746653583,96069680208026754809590305127376473698719460734013850041844045732486035,71898042249809887172286579573067160977675197619929401375804899628027493215871137086652521523005318775306761895811194395627,50423247832956607037954553130738746101386471032408039542070258,744507622085808630205598865153756552434534683990933541978889587343514246131,308732605535057892321853812224664805027549912052,2652566389646579517074223295303389486822826845985724860917329556621802790607029717312519393855616543417184836247694629153253946867032732572671]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3184361633572427733387251106340695645976103287578941235882114225265361542415014831109563999845172200713577415916757385429464520487039218059406364370103167313693597247993584214639606389662419462913409689797730846558319164360941768467875123959891458679615497960728286210747101578470299422164673922299133499457325395461559751162278623818179141907076072868605470227838073595144431431694413522587795229605383940938923075698271425507066180728080042307748435214485956654345592024224340650593571271727002250120499685631236906472345461517169557479664996662473964068896661020527259957347665268356996030184760306766646981287026633244840607134743113146820724751505468634012836335322716784251886044777114539025575939338796627141220184028012192146720242605161378266078750314322336738844082010680089095506106513646871172369019842483837372931119856725814394111299230856548104668125343959887007131644408242207945969272532497634623790399935747481767417057260306077787404974118436617977314524766355309157440576689395656128122765973824863016544569267204885898571798735449543353854969406018489488085951468909135630133758100203095381101773905432138515182391557163434206446889512256518382237886148629865037000840794183737705993601254732261365560015604898057273614562154776530416169490593877172902427793030704310833990458250445606263242065455469695181992861269533921380922737862611255373024232127557228345727530847830507179908238361749174698478862117636628906051929511750074883805039997929393456218653837574579664564349867382619441630862125052099370256032523730440104851883299523690377244970513734276695059344139231264683461442097981741009637581285726468487784606780053939510060648217514424201347441958664608829710353354811807459681023743328414161476649178220622321668413378857416986088736142769619872767042269708831175211308111128327501867061884091578643497632177753412480705414349581826269282935904828422957006087977182398102420342669609609293347326432446853544730303190789092376332996052736898643581671317758298058905083836661335152573984489577765899825581390266888540658721991260624114445401255686678394713576823049780430315178048358357044536955775440412585438501367069173294692497689400161691465609381592921155922922046424293153144004152193735278216120669384308875997732042637189764108668435586367761156842643671032644807351786711078620186613308562762841280973067738919454362873351072043004570575852227773238949728393513884405503102417569967543337424288296384415899628452510977101925366573961055028172811794199285116912664155912783119490021297063164587609508638431824854676479610002815885139197469054119352884676808870627706923326350148840431234928471731867744331260507010668294715567369076183429667652162087335134062720762258838206288877510707887369472433816405406861595595036840789449642820369958680193540700441385763862776553834632772984766865642898659141216058430049492706212336653509422350134698891598302312172193500291441415209253074582734712215068898185880262576695469508915592505634442577795861259612985284268354441885858152309727287018422241345832085142510642725654084)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15503581737923242524092837450861311109698246904105712275563322415157153078005793060573998125324203376876625,8615837084598515163938790482,37212286064288032692953225855205248040279125,550772536891161487493021365598002263,8451637450077652281172532312,36957516256756593079480452954438612071586991,4601143073355558255924246935057416068273,2497266305552110165917420495691206671010538782301364,36348613619248818948144110744542389,334986226591504511008185324701949402295,281815159173344406041517426980057291963,34401264523347696187571032771796156,11419337386788289903666587921644752634421615806,2931567749430542671314674818239,297767842154857184857697456816582466752,4736722380437556057614031569266182364353,572763808951891156921604470799703250,2592645887537681562776954506790303112754223260172668928662993504931770179866199263333291233279312903015429703051419688151,127020182152290725268295434861528067387589594814170146694146847638271710710655198436738894281505078144562994392,129500668095365595876847965968146626461882099463298244159200236996070629741802399275062252436044093750211878105,5497676998130797757910383356586497174661732792424935767878382108710515387996463307462371203209149431957405127836828802266,5588459220407290638015474264977228060868636511704088157001334976713897530957992880711069672660404277593823598726495706331,5497680695827042283155421770369923149693555085352200722410447135109767797544022428519059674178777275892328647760296385756,5527941436585873243190452073166833445095856325111918185451431424444228511864532286268625830662528891104468138056852020445,294861819739838462502290503202071885714492857566,5568285393234736664658787396445954530600435685197609848307345450490923721410986308878025568337903200785730605195458616544,129097012338404530609608708509480333603522498683866334323699117520481269998556878597199668831749323507156229345,1886785534465027909627727282035473230186388364177834184932332534166581313002730580515796345181356268773,1404068271355907241415782042569158113654252433725994307715964135,5486801736659183499661780720893,570911811031785120832593610996784384,8377999082248366001298080975226145258579672848982409829069973725050961033660040319075135478930738,562241828791704656699659594138560209399593386338589710009738870218509248016177202301576441416945777089846,562238001002730408203822443903963739611180499406274162121765160469824119852831259750424586751489626709444,1345615899992992217370018262591802382477408155177020159187590601,413067246247703258840493953151241757404476281886549888902077980106,37484279970400741692697555960438221,420719284917758745431213264226458801212209587064800792476931735784571916279839164593903597101744300042905571532069941286946632548343281676890704490017168895]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1992962588738284353779563310733598427704292295635457499588562727226802329865600712237460841344639932714619731791013373830889798180313562636221841324014412806709510544453678852403888972294521700751780844758429039229000308649893823841542849162922887871497867305962576628968330514392507410881880344397725999729611306657109383181367246343322563757716477624336724270569438702493703521038052109525402289432814969022581596391059747737118440618107702502160239433018121046412023808667827958744021119946100381365944530958633776391108850211317244051525620457947399875169707500027043294084867650845557543502120472178839356014210380357316864720672483495073060364722691914963405654548629273898015146110885200305408058288562395852336168385712316276266140348697963689741172075839104255563047038348999538545840215055176895754123377564809378636690342938690857104785896258106878440147295169801901647921285210816059030417257961646283876601516087691521040775808156832704015921396458097861250293203020698528079184266567578018455294746569456518039494756817254107621693564323668331785989366084657451523089183576862861576400625995398708479681228081964018391221027051480621196379581429891846347196623016490308518330428611004770697918931951213973640196746372303623251777416070202720048881821825387483471243769568001839658372568988527150084220946911671522744366478806347288574329463058092934364253659114448444718260481082787531141449574593845837285965093632333906427794578110163314228280256700040224744490304986849028026120273547127956194894316400497983612155184909080755262496167729908949315815070828524826363862722725593285059971792388679491750439132670093009823344813073570144595046304882744173750894509359552673255824321636660611155506293969821177446499044956300547876270256226506146971215581568902415991856342688294889578989232599006073512076846489441729398513527900779922514537619964835250631293137832205544188123538562385148512975905874947463763748480356994932711637276720479486975637439455570028171395290557818908495228822906999399396777453179922545893316701738241777207517216987366994875401184339527679741716038589530173399332820320302302630646821752848311822615341196896912181208446007547212002817083761633660108840662323628628941095097627860654680283046720321513822107971347847933346399443793208449191231130080565378075279675534542515874295905685464856661056456748716030440389875023096332817373036083337121819022075529718277620162488426477343669499089658037457673904474931514503169020724332877651825737242407235624006252764952155089068089105346160473904370934344241021017045948554327596503378198356826523423930869929301444247923352591066152002449375241360819574130685852699589072425262153105209846392827878293184236994879263629596376140208042686698198017160874918649600068789609793653242128390027649849393900072608582104571954189747273935911643899281318678858658323499966364520337709110071809907399439239910409378071052678891586702137254790848708380591609502982395383900169197446)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3169280052007283877461758484174,165362955629878871628165665533530584266564116844454248292058,21073691127132418508981724203808669957754697896317112874586683122671998153628354352112784750591420580151962041558017486462728,4199335635830786269336103493389,4437086614293658086721343987470,69691383182590831029883487756047,3169281252668782003083959246608,24015393121575798863379501210181394,29856974733472189069246165207654163,1001911597385962712688042907164116481482517,1393962083348150193603015755314243567001366,126764632968600559383,4199373110760162767775937896220,32453915541088109462127916481748765,69691375926674459633988532281140,35988370805602501830605316021668694835961658,68632601868808213416023945033024815553775089400913625231321517870230071308035391918553352278942785343,70971833088759195986056057571108074617373507311878766911787616169581811383825994690286283176693415958752409765699645448005,70971833087707030547545163024844704589486020870211206128499403017000000916989269455937455639547758214822382826252067249990,84326678745615922581590876073993768583249625294257618893262662651744499910352654731117724214343724036726028607303,737268005475826293978226111810070957700319571781559411043010879307,362234426345247027546482342635132526413,1631361387635002802742304345586505555779840617553239887,671103149185888398182252936748085145316617863328559293720123404776390620064129396767235578695933654390636706420334416,127849349088025055620117904055877244967052735281729035246046047248703639578627063665670426932749460973251829586,682184963428624345460706416776250536699296539998377700595483862296334729312362987251695841080120036914613570542608211,5538024654730690122220764096520376382243037677392703673984105284530119105055846533242410790706452412599648836259409928021,5578372309075798068934137833582923442779439330405660291372084336976066724149859676908498999351454566215834823321484107606,5497677000385582175507390359457829321706636024379747056596126232084171485961833389576322582061450258983462849197335748439,5648980704179736975682541873442380798718142223178334371801047678756475057564382678324153364480208335044160300680113921880,125405312754712075365658255632584535652398219680790980971586746096542210972832339364734618848745605061081669465,68632568481778613432716234477167627598356212010332777761816832151947656238490588242051230133716623194,1905103759285085634494346988187583309121221158161564839087398362995264669371025353872793268038924345179,676028399960437708083787816760603097042252830737367474553616941451921335285566548093662361977794268845737534919122780,562238274509276884304068157710539289016525532372284417894985919010773950566524615312708178614701950869341,83124224943235719968911462008437628025233275829216559119460529674320008889493975208064310327170722460773677899614,81921771140855517356232047942881487469026177758508564899151693337656266428842639195411530253114245634944969842527,8415797557062667198098849247672533911811941223016757251342583525206975662859762975299204917550288237151380864367697761,564772818237832415170847987587259111478981808691727198330782885268395527647264141039129809179951434990699468598445297790721890,68633102490769757379324506366237199042551949409786052571814474208106904640783621756182263910681911140,36348613619257083251618719209004901,34401432944856372511155326750596966,6277847120231589531536093188682777644643781145669902540651,40242836246231619887554211526123374,196734181878692968323995854476166864752,1948301961099550120000703907173156331086946254421705784706807332471861241105213028356457653285129658228,557336846411164883361439989640402801812770689136462759267070992227306283527518248017031310757852376552136059164430399206170490,679722338041349690510105883355219058911185996728223856789446238967414145369908388074298933556970066876702245183922044,2967419103708201272163370914368746516750205,184169367571315322725134444112179844047429137702784,1057562725078452393659704208271892041335816827565455420683020096134302608811881437627210836361569409471692065054594,766318296094605451030053127822903878497526084593786763,1393950781015517679604295926526328203157388,40891873363220765341764092290703251,212686864563100137416446630164515626900,271178820010007230717133407032022146965,364227619351339521777240319004015730585,4437086614293694133112160034714,69691372300930018442830211555227,37731538859416287578547302373870380847177233154897499897930328284121958340140877720952132835842163839168139075484,8589247504806682855256203165,69691375925493147428529279967137,38313243082525767351176026633343068502335394,38182532481025011572827645830211480690398824460010726368824827944616293149198773277446083581015946171222486785955,316485093693564643893671204442175672943630769064046500080931824332490745882194293168946424583790685214818330365501348,38313243082525767351178093281168873294503845,1393956766030548562751304224909013226364840,129097012334850147975951127366134470076279321571094489744820330112438362999250005365444605521413382288816840619,265859879558094800544812337309084131247,45699609612462745253161004858947913793635779281711741667994499463818551131317833488422957361547035644966814107569133721853876,36348613544293647046401456796639157,14800301888879412001977011306228042528197251348655065329239971313310243097862581767051730283577639623040950,271180036964455537027206124799605350328,81210061156651566058226693549876793087346998975487318662858898575165112163645755894786217548825337785,87771813331000601831344200231229657183406507268166955972136210394394971161243883664456757079894499258,100895317679698673377579213593935385375525523853526230590690834032854689156440139203797836142032822203,1013673161260215016856193021991060152775618569930599911827116834788190602535066362350803876246946621712002921373638,10000216203717714521024419914887701224067652877742838550128421435860608036399323220310022449182013608549261257,4722653366777495269352516043917138960333,37731153544924098125535041519272669190945233256357320817296477935100555622411908925827171815211829285687792869326,4341995669358518225,127867697082421103004168320433970917230373161215025305072268985261998924605189240146643180243071848628051091421,15606609996096808547377673834945952754767179599820438872808355377033571988454669502805872926468837325512670,1855890617977467866195965688077436828400774845966467559267818524351040726889039395600264221555905634278,8163058316718297750971202876062302539518582762,127867697080233852279385308509598415003255539849672135641375769902569879336973450740074138887282296139162951660,1047492174452158215337801542584340901691493275540687184987018465773355182661707873114978941355308521319375359287279,1057562725076209914753914540109662892880056309218233010779743149775695091052353714100233942174461555066129071841264,37731392075504864213970559281333081513613022174738192524821652135084450378696250280023897528487323964013853908981,1867920496963774431780014450326583745910217277836380227668160262686295468384635963177993544029532430326,683416276525939834728083826684036107882726396144565085727108528458515439815358048056692621187582758947787262151204858,2532094851809429191429186028551222935652133690049602424714702970836007923856221005427467526904640062718574112546761056253,129097012334850147975954111791316495394159418232818439600382716149737340562568855139641352212578121469527171071]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 456006759345413221349329544533691624614527973608759311633911736611460412753219709325080685262146450811153549357748308494223521512062454125487502915161736872963627278376777099120885893406967263817812628497735729478604657718129198548399720744628898575659261378846926298708082775301229648517280201799071920342790102504468827516491755379852445660893714677489210242975468043318106123404962882429874852793182882398340382357012645465036479601135322574623666379210261970543494756226996874196072599045256495327156817771843412947280251077628400126150974884080453390170016095225626047135904772574249973047605233559407399619532769302648684264333547401738509595532509199416922659014622908661736831539114988714757443600507531171590049747196285365736948400605030080524348179872042531322153246506841271073499335645387887071778945180777266835807277613548542750992948222338163818828668928749965773006670550585005716473781191214749303965168553361968111914401260001678111413970680121355957294462043595113063631287005870088301073857454402382339793328075325080817137160498538489458092815842375316573151027591326732213001707133237858377227699107726433990473025667020353498380025041730895986250021655835898130646729188205446761875196029941242480422261287183789854873807863729453994420140780706224457185955171765027472288191072961684461620918304194949962591175291313733944572189885628074461944002410513795281886618496134535534825476720289725222930652458734700574928973321256321904388575503570359229006231709570041816236179896195468489850790919423863276837425329077499955813875796377744688865385971343348640318122908653305741624634239322368078961021920469210642064832935203138201968741674701457908375132904071404915125306673154088395496116957795718707267335454247432725407572307730282308832083833114461589513923858881593992690147960559570205021363431883161834976545008786664964685560528588856080668890418945259482747991532808743524034655496427617081457033428069273626786144330577822797715974294865207794858395364168854664263028677130953080927539793056373537382477838873876148489763244146306728380934330648008423667894228507793501370833727774467550793139983667732991554532343133187860141700309464224243621135267851908593235736509970047236869876173114061182359595898622480010523221698234262851912824395996236464789456178541114888196345859309186971337613536529919968687742461547115091214099781677322758885432010686953003075530522920892613841801181213762851719808356274548532389275187190760695341563920900436110757706388154284126830716157496815220202832157462914538224016286973708509309818773843359066504758115512865269699049523618760120469677711868967391269863231218373878668799572714828106768844592023267343738273032626170748852527942319383638564104583504921769214728829333196635167747355438770665916850884291238919754858832696070209075338457309262439730161550865389889795332107408314916658520864212133252724123808161948215938328747496920226437821254363478302330136609969449489786293980555189835627359738029019691070689964578861288955315827304501979473353770937407464945755894437934309270396016573749438171001170324376929635845573770381809034305619756340750132615813474732599670825489603332285024051547161833893468834241547517437019873949522172800800965393391344257409501791204606954602470340331920717563038608)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [129115360329519701906484607001015252526166492569132850003582233590625410649781375882233270335963757001536806926,15913070617227907450912412020978124624569567004599453314725874143881253003377852475956964308270687698657296,4605853704214367446964726747958089500847806793988930959989565697520749954487156773136806693688076190523432981,81921771156535371790702835821925881885143728948355216371319584274616093232688429986351223910160802549877816008731,84176372035998251689476737194843645431424384195307203447198583607287013896798454092076374948610180504788473585693,15106670098700775852857928061754388964943088454186524243936439078726167109238778361987092217261179912953888,82522998042045618662571754975538103883372940340592943779372130313820030813667111208621470319610458449605786968099,10147000115141079097767512452187034788278633037049608542047627121581371100468986248026503636581061652488757284,309093609840018211844383060125881706012223350836079162262265403317101286677975024370366088759310725239754867878240296,38633434255168223299822034425546138752885047572341543918685438481757708981411534038794965702922049701113013313579,37731153544924098125535041519272669190945233256363904844639688772494782545318242009157813226620422873433346514991,993532060070346623093812836392509094150509593296969627034530991473194616616613360374747317436389266286808811020336,10293784026564443674510604989486368352489613196356378533966832807302134164538649275742984823980109696428253233,37731153544924098125535041519272669190945233256365550348755639289048639596222784466831033185035934358604645244978,309093609840018211844383060125881706012223350836146588457006197055886455572262494870231688510480541211640613566521400,671104051466630001468648865626413436974194582004770246587047651877892335435439889077145783045904121230299913227706428,204621648563713196595010806372658126017259879112770,15155920423270714932359023694402396445226745770261946708367438155470700020921750709650316063468208015908932,562241555385364058821954716463879965448573562126430757716929070155149288245720554464514286568862369554506,37731392075504864213970559281333081513613022174738193730515604857051170989890776660444346236371001106180178288716,10000653009450067488450919322270288235181426378082488395886093163433945037559470929337935381005020802757435473,329669314529122176416352528661294260310,32453588691065453448841339924095064,37731153544924098125535041519272669190945233256357318808525833908877064832748281713757766135642344044705511219295,1843313926309965547630823800271510505549994121738831587758370343364183497143642984041729020788023074912,15761152383540700619959986892567130909069867901664300497849213521713031303421655890544411033663339694760101,562238001002730401240811429890425761226916624331361318204934002035150292910695407221789206855933059244306,123739399567897340924828747563708771367247865506880600791131205243870851666864250026696106537754079538639380755,562238001002730410690438625952896950388091740140378362620391981940924357166502334611968356236676386890004,122895392077212994608555467665296917061404365296217507095673165303710910542618280651031095939059830721402216725,15156421302885682871455644628838425168418592982715374605289069580363491322697937930564513108813525767266582,68632568481778613432716231762738369417902928501202620843334141518376561767737751479630879861816533271,562238001002730406711852734674603813145033754965811641816742775562137300730807379803200764908168261247257,979854148068271818374629320167662491568010054441854263105982872735599525650984063122205997593689516299117865836828,8304010537043681418085966643543263758996009395714635495263897858985953570825982268061225295950392147454773210724278557,39022922238159463419615121256086566595622724381301893509341569708986433915542874784150320732183551556457878790471631757235975085990200,1923695390445741235851513257118083090726723098324157144797017413149749269864220049220193130043620303171,309093609840018212664869145493105323861230759831624093790730834248364847975650011363185678007501646294564075361902980,37731153544924098125535041519272669190945233256357320817296477935100020322856052573059439073109185706087462052232,1393956766030548554288823487606609003389321,562238001002730401240811370601257568932358436356030400481415244421480192079128530146067453705147803345395,309093609840018211844383060125881706012223350836146588460622150955434849583000292044994594677077938618728142067573236,2532094851809429191429186028551222935652133690049712852669416660626922287783938474103687337406975283433187641695913746936,8581056795392794824482815442015362655010450705023301739251429633122519433535107711270495147191335768937297833418138108,45701032111081931064942516758693106151699127306080018306500033066685366788574906444032613028689781345887211490421128913068543]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 356068900006661387782967825379853483643675110944355970068963947627989524680398373213620423888393463867062929419906061684867158281131744581190684049488451874989826752500696209238791052079738229372060185728084529491793046893941566566997715887830255495897418486984208575574920590015960200216959652954585131579461384821534450632424286731597681292680817612373687403106439261834685146274860521507300515709718062562507141159396445195345470059811134586706664064669939997052550302354884996345433580651063655849137709061928676839007640698997913499867698061571408096450923975085932708979632290287992467237991761702092782844984127866874154930531501656805062671917876105429486397088407146177818207257276176021054041587469839318619107991190489086330761411470923572081232480530093574805374926065097044494190659185017341533180120288273498958980938009978325313359404663942608309842241972364983359065891394392650687017760153608062698779451969229754577404416787244974758336468980390482868448079599129831879901203569000971722179996994135350066328793358741847709049435461305150170161949473275640141372236885426659636005600130268077415724623032962986663303992282481461714138569521396337454769079928424792358275670755462218437341717001706048497093040979107056543839937771508074624427255112651171303593277472804347244334585718342321351376543984907614717391065932108864790694261076650050024446998503884173861798382293789870271233185615105600899303826582095722364915110488330920091234821319511303192193860509140261116489565610149515463550798908315016338996271034596441823994240594328985372718508318297520168146967139131430611366254415034257586440977228935100634510792708267969461437357255369639251562700922064118735978512072835352882243445478996697628692932911272100826367249778397114787426018779980884635548523052599981138620499451931553216759341264509508687560017332743074635269091327943051448599004869363690257411803486188626657344607830644025918008663829551626499200094247456805193622721680236922825730886928878132025035791686087015438592834920552129925147630927173400281227759072804057958672335723559293883295763460743654226974928081021338068017291993975054463431620078876988201426504849251003150321637032070435186680947679230023072933943680365283685459064295528594108277659479489619627017494963575388661712369217889505185747009027406172511345797080111032760512263609098190811805999758367996351480153915510879547755717330259428830887912710040092866801989740046467877011395798681528149495158193841732269185783745688107119965262235481131528623713712678400827369653809152217739251681970834826734196929201502516561783744809460576901478230693775799327838645436183908854902129662983173532832559538683411516061494794427165663197329687895049661186124408668386335121125739914660060894608361221042099502443104793858843023948662333108806267975445324709095258638966065986699987134867605908300927232569050128210121746387060566646436212079647391184871947948532710631186249886530498443145742188517292929757495090974768755932172481828597432651413186066446208149917587047119347735895689561567783400743238266516499807482777322029651003872114424386885254584269647958402601573146781494671833089166672956999627490286185011061794621026582647945092409677223000340006419576244647997178638667810691800999049103149392497507972)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8377999082248365897548368135099898610583853576806960552164812195607068368924745113290851844465484]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 333 s9 8704 (Replay.Compact.unpack 333 8704 2338239624984869167505715732234619124651412145117385952880684961217391168080780022842704513484234416943333272268321209255363497530170011518111930314352756681967981461953415807574175016518788854042084935355393614329828355584100382143308067134751629744080021270895325475564959046200584551279733358241200853572821860890049425157347357247935564496898990991799577805272971093831256045212767153287074203302877384023932340741553112290261642578102151969815678225554893996149301252520682701067515853512562465094758010809442677726430012040904180491257509110877815185844478222435558777196029989779821609645702850579522952002683481739832488429539269291418259119436517596532320839421228873313561983034999434164147452350602603276683185669130084227990654122397277789506775183180205000084959411759388603845521068454534089618879514703724692269257201625367347855345036225677210838532696097986132491630295836674910565811349254510172405636570782143800133734827659231531714758952845213429042102285154981843921071435375934107581340892561907674039321936035087059591714766217609968219368114770083680936063314524019290461686393372141041396716750499335610336773710775760617194923698558075814157472957965132382876975388603999061571964823963917614358110067647816156447197242663831663451393939953036185691377741641783810614223655133043693614929617575569117168370581692246709682340193321439917689011213271958864863556156307622934356506772964137416473309189456545809323551038165123342066496395269201776788677681619364996619700908889682311108763171837637786080526330847399007407872847596032354392662494644348378951905416055256456360434694395841253933329203542664432395502540068122123582124461832208905362543057605579730949584997318380708341481342806711024606403370636091419297635590734324715894330703060604586485958732503892539333443892024902376049314466557325220213125489443101165610817893204549155128603439028650426766432559916339979240476657624997368167047893677639421)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503031305676822354136542590823910517269213821949002561775855877589303944 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 9036
  rw [show get s10 9036 = 3618503031305676822354136542590823910517269213821949002561775855877589303944 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503031305676822354136542590823910517269213821949002561775855877589303944)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = false)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503031305676822354136542590823910517269213821949002561775855877589303944 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503031305676822354136542590823910517269213821949002561775855877589303944 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=140 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b22,b26,b29,b48,b49,b51,b61,b65,b70,b72,b76,b77,b80,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have b3 : plus l z d 3 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j2.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  have b70 : plus l z d 70 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b22 b26 b29 b48 b49 b51 b61 b65 b70 b72 b76 b77 b80 b86 b90 b102 b112 b113 b125
