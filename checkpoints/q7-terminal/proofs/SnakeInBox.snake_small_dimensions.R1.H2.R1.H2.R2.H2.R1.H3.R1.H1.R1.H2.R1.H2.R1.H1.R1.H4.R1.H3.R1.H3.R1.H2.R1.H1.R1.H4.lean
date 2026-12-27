import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4440547) (.fork (leaf 138003676356763) (leaf 466329117457)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (.fork (leaf 72022508068867) (leaf 4506053)) (.fork (leaf 62129454243881) (leaf 52615184480)))) (.fork (.fork (leaf 55597677) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))) (.fork (.fork (leaf 136903762043033) (leaf 107211444477955)) (.fork (leaf 16404059292234702979) (leaf 139104396091565))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 140200551768223))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 121510599237829) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 105014166282395) (leaf 21441080778755))) (.fork (.fork (leaf 4522455) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 141303956250857)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 4391265))) (.fork (.fork (leaf 689) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))))) :=
  ⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 53332555800657) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 472101184289) (leaf 38118957065))) (.fork (.fork (leaf 99509627953189) (leaf 4473219)) (.fork (leaf 4538825) (leaf 120409073868827))))) :=
  ⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 58384713) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 124807926014083) (leaf 452503003883)) (.fork (leaf 601) (leaf 52828443))))) :=
  ⟨⟨⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 35 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 70926621089857))) (.fork (.fork (leaf 85218258280467) (leaf 460020114175)) (.fork (leaf 673) (leaf 54139323)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 140204444672183) (leaf 4522401))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 455724622579))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 35737953542185))) (.fork (.fork (leaf 88520954880137) (leaf 53598585)) (.fork (leaf 4506097) (leaf 470893077275)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 132506789224649)) (.fork (leaf 102815008776219) (leaf 4227393))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 72020360486915))) (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 56630687899719)))) (.fork (.fork (leaf 4588005) (.fork (leaf 55450203) (leaf 42334217805837))) (.fork (.fork (leaf 42145980485) (leaf 110511187370119)) (.fork (leaf 435992208065) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 16079800114231795843) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 62127843418129)))) (.fork (.fork (leaf 476933612333) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 128108608430249) (leaf 70925010280529)) (.fork (leaf 43756789853) (leaf 53926305))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 48453926946))) (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 137996964618299)))) (.fork (.fork (leaf 4342099) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 95111044505613)) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 70926889525313)) (.fork (leaf 85216110829595) (leaf 15940131898786537499)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 4424097) (leaf 4440533)) (.fork (leaf 4587973) (leaf 55614063))))) :=
  ⟨⟨⟨(monoC true 14 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 53332690051161) (leaf 31339772813353))) (.fork (leaf 53565813) (.fork (leaf 88521357598865) (leaf 57465681)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 4489697))) (.fork (.fork (leaf 54663675) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 42334217707533))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 53205321)) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 16516610251866202171) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 4489679) (leaf 44535388905489)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 4391295))) (.fork (.fork (leaf 132506789404841) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 99515801968661) (leaf 48051224604))) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 53008689)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 85218258542619) (leaf 68727060930605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 53332690018391))) (.fork (.fork (leaf 96214716899371) (leaf 53823291506)) (.fork (leaf 641) (leaf 69827109511271))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (leaf 132503030833297) (.fork (leaf 136904298930329) (leaf 4432411)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 4325697) (leaf 129207986053219)) (.fork (leaf 448207512287) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360519683) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 16516663028424859803))) (.fork (.fork (leaf 105015642808479) (leaf 124801482776611)) (.fork (leaf 62127843385361) (leaf 4473335))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 58399683) (leaf 53332287348809))) (.fork (leaf 70927023611969) (.fork (leaf 85214097530891) (leaf 16079734143533146123)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 53959077)) (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716972740661) (.fork (leaf 4210975) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 138003407855771))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 70926889525345) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 458812007165) (leaf 101716973658265)))) (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 66527500755017) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 35737953558581) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 80823433846787)))) (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 16516663028425121947))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 4309265) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54532587) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 24740152582149) (leaf 4522421)))) (.fork (.fork (leaf 615) (.fork (leaf 4309361) (leaf 122606352326811))) (.fork (.fork (leaf 102814739554331) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) :=
  ⟨⟨⟨(monoC true 10 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 53332690001951)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 85216110796811) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355))))) :=
  ⟨⟨⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (leaf 4440573) (.fork (leaf 4587989) (leaf 43432789811215)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 114912455172233))) (.fork (.fork (leaf 4530727) (leaf 40134925950983)) (.fork (leaf 53332555767885) (leaf 136904298930377))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (leaf 58384685) (.fork (leaf 72022507970563) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 51944013910) (leaf 629))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 21 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 124802288115811) (leaf 445254361817)) (.fork (leaf 62128917192777) (leaf 58383297)))) (.fork (.fork (leaf 70927023743073) (.fork (leaf 85214231765019) (leaf 15971660945005240323))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 99513654485013))) (.fork (.fork (leaf 4596271) (leaf 4571547)) (.fork (leaf 56892171) (leaf 42336097181701)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))))) :=
  ⟨⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (leaf 4555235) (.fork (leaf 452368769771) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 96218475782191) (.fork (leaf 53332287332425) (leaf 4210991))) (.fork (.fork (leaf 70926889394241) (leaf 85218258313243)) (.fork (leaf 15935627749403353115) (leaf 132506789159081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 54122937))) (.fork (.fork (leaf 4456865) (leaf 473980461859)) (.fork (leaf 74225826193411) (leaf 4440493)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 455590388467) (leaf 25839664226311))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163))))) :=
  ⟨⟨⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 67626341195803) (leaf 136903762026697))) (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 87421577486363) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 4571535)) (.fork (leaf 54680061) (leaf 4301323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384669) (.fork (leaf 72018749874179) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 41877512257) (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953))) (.fork (.fork (leaf 4391281) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392))))) :=
  ⟨⟨⟨(endC h 13 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 4243739) (leaf 16512106102483017787))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 123709622067353) (leaf 56351433)))) (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 70927023808625)) (.fork (leaf 15976151900248694787) (leaf 55827081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨(monoC true 9 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 4538755)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 55024167)) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 4424117)) (.fork (leaf 69825498701855) (leaf 88521357615255)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 8246941245443) (leaf 66526963769417))) (.fork (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460288582399) (.fork (leaf 138001260044443) (leaf 4342113))) (.fork (.fork (leaf 681) (leaf 96217938927759)) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 66524279119913)) (.fork (leaf 53746059) (leaf 138005152948451))))) :=
  ⟨⟨⟨(incC true 19 38 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 136903761928345))) (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 137997098901611) (leaf 72022508003331))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 70927023825007) (leaf 4440517))) (.fork (.fork (leaf 66528037642343) (leaf 100615582834823)) (.fork (leaf 42414448713) (leaf 110512261177481)))) (.fork (.fork (leaf 53401953) (.fork (leaf 1228113899115955196763739390064) (leaf 16512158879041675419))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 140200551833775) (leaf 124802288148579))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 4 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133) (.fork (leaf 131405532487823) (leaf 54483429))) (.fork (leaf 62128917192721) (.fork (leaf 127005875364007) (leaf 478410187567)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 66526963769431))) (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (leaf 136904835899593))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55990941) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 134702322573365)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 451160662759) (leaf 95110776053773))))) :=
  ⟨⟨⟨(monoC true 18 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 16512158879041937563)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 61 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 51272843340) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 4555189))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857))))) :=
  ⟨⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587991) (.fork (leaf 120406925860891) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 43354087511))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 139104933028021) (leaf 472235418401))) (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 4407707) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 140204578791547) (leaf 124808731320451))))) :=
  ⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 136905775325399))) (.fork (.fork (leaf 70926084087873) (leaf 16404006515675783203)) (.fork (leaf 48933703852041) (leaf 460154348287))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 136905775440055)) (.fork (leaf 4571565) (leaf 4465183)))) (.fork (.fork (leaf 96210421899279) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 70925010329689))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 4555249))) (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 4424137)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286777859) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 56629748359175) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 53385567) (leaf 53332555735117))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),⟨(monoC true 4 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482776643) (.fork (leaf 985452865374135659451705769998) (leaf 53331750363153))) (.fork (leaf 478275953455) (.fork (leaf 70927023743041) (leaf 85214097530899)))) (.fork (.fork (leaf 16084238292916330507) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 441898509007) (leaf 57809787)) (.fork (leaf 708149458509379421723259224078) (leaf 88521223397525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 3 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 4358523))) (.fork (.fork (leaf 124807791796355) (leaf 50064736314)) (.fork (leaf 55237185) (leaf 40266702889))))) :=
  ⟨⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 52642485) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 66526963769429) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 85216110796819) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 443375084243)) (.fork (leaf 57990033) (leaf 76424849481731))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),⟨(incC true 0 1 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 69827243663455) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 70925010329693)) (.fork (leaf 5218508) (leaf 140202833862863)))) (.fork (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 97318390276241))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 4243741) (leaf 87421577420827))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384671) (.fork (leaf 72019286745091) (leaf 4440571))) (.fork (leaf 625) (.fork (leaf 1178586625400023222798062420060) (leaf 92919001325703)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 16084304263614980227))) (.fork (.fork (leaf 53332287299657) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705))))) :=
  ⟨⟨⟨(endC h 14 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 53332287348821))) (.fork (.fork (leaf 70927023808609) (leaf 15971647750865510403)) (.fork (leaf 457335431929) (leaf 649)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 4522395)) (.fork (leaf 56875785) (leaf 46734412161093))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 72018481422339)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 117110136348821) (leaf 4440501)) (.fork (leaf 88521357615247) (leaf 12644987756547))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 4473303))) (.fork (.fork (leaf 86322064891931) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 138005287166179) (leaf 123705863938201))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57629541) (.fork (leaf 53332555702301) (leaf 99509896421429))) (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 132506252353737) (leaf 137997098901595))))) :=
  ⟨⟨⟨(monoC true 27 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 58384705) (leaf 72020360585219))) (.fork (.fork (leaf 130304812884013) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 1105924)))) (.fork (.fork (leaf 54499815) (.fork (leaf 123709085573321) (leaf 7129))) (.fork (.fork (leaf 70926889590881) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 458677773053) (.fork (leaf 871577492225609516479219892256) (leaf 657))) (.fork (.fork (leaf 33538661785629) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 44535120011273)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 49259331630))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(incC true 18 37 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4440547) (.fork (leaf 138003676356763) (leaf 466329117457)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (.fork (leaf 72022508068867) (leaf 4506053)) (.fork (leaf 62129454243881) (leaf 52615184480)))) (.fork (.fork (leaf 55597677) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))) (.fork (.fork (leaf 136903762043033) (leaf 107211444477955)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 140200551768223))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 121510599237829) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 434381398715) (.fork (leaf 105014166282395) (leaf 21441080778755))) (.fork (.fork (leaf 4522455) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 141303956250857)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 4391265))) (.fork (.fork (leaf 689) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 53332555800657) (.fork (leaf 43219853397) (leaf 440421933773)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 472101184289) (leaf 38118957065))) (.fork (.fork (leaf 99509627953189) (leaf 4473219)) (.fork (leaf 4538825) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 58384713) (.fork (leaf 139105066770555) (leaf 4407763))) (.fork (.fork (leaf 124807926014083) (leaf 452503003883)) (.fork (leaf 601) (leaf 52828443)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 70926621089857))) (.fork (.fork (leaf 85218258280467) (leaf 460020114175)) (.fork (leaf 673) (leaf 54139323)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 140204444672183) (leaf 4522401))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 455724622579))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 35737953542185))) (.fork (.fork (leaf 88520954880137) (leaf 53598585)) (.fork (leaf 4506097) (leaf 470893077275)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 132506789224649)) (.fork (leaf 102815008776219) (leaf 4227393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 72020360486915))) (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 56630687899719)))) (.fork (.fork (leaf 4588005) (.fork (leaf 55450203) (leaf 42334217805837))) (.fork (.fork (leaf 42145980485) (leaf 110511187370119)) (.fork (leaf 435992208065) (leaf 57285435))))) (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 16079800114231795843) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 62127843418129)))) (.fork (.fork (leaf 476933612333) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (.fork (leaf 128108608430249) (leaf 70925010280529)) (.fork (leaf 43756789853) (leaf 53926305)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 4571523) (leaf 48453926946))) (.fork (leaf 129207851573347) (.fork (leaf 450892194535) (leaf 137996964618299)))) (.fork (.fork (leaf 4342099) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 95111044505613)) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086))))) (.fork (.fork (.fork (leaf 55220799) (.fork (leaf 134702591025205) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 70926889525313)) (.fork (leaf 85216110829595) (leaf 15940131898786537499)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 4424097) (leaf 4440533)) (.fork (leaf 4587973) (leaf 55614063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 53332690051161) (leaf 31339772813353))) (.fork (leaf 53565813) (.fork (leaf 88521357598865) (leaf 57465681)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))))) (.fork (.fork (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 4489697))) (.fork (.fork (leaf 54663675) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 42334217707533))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 53205321)) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 16516610251866202171) (leaf 461496689413))) (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 4489679) (leaf 44535388905489)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 4391295))) (.fork (.fork (leaf 132506789404841) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))))) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 99515801968661) (leaf 48051224604))) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4972718) (leaf 53008689)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 141304358969569))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 85218258542619) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 53332690018391))) (.fork (.fork (leaf 96214716899371) (leaf 53823291506)) (.fork (leaf 641) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (leaf 132503030833297) (.fork (leaf 136904298930329) (leaf 4432411)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 4325697) (leaf 129207986053219)) (.fork (leaf 448207512287) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 72020360519683) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4506031) (leaf 16516663028424859803))) (.fork (.fork (leaf 105015642808479) (leaf 124801482776611)) (.fork (leaf 62127843385361) (leaf 4473335))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 58399683) (leaf 53332287348809))) (.fork (leaf 70927023611969) (.fork (leaf 85214097530891) (leaf 16079734143533146123)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 53959077)) (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523))))) (.fork (.fork (.fork (leaf 101716972740661) (.fork (leaf 4210975) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 70926889525345) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 458812007165) (leaf 101716973658265)))) (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 66527500755017) (leaf 52883652708))))) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 35737953558581) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 80823433846787)))) (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 16516663028425121947))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 4309265) (leaf 792339658304644129070137081888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54532587) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 24740152582149) (leaf 4522421)))) (.fork (.fork (leaf 615) (.fork (leaf 4309361) (leaf 122606352326811))) (.fork (.fork (leaf 102814739554331) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831)))))) (.fork (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 54876693) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 53332690001951)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 85216110796811) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (leaf 4440573) (.fork (leaf 4587989) (leaf 43432789811215)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 114912455172233))) (.fork (.fork (leaf 4530727) (leaf 40134925950983)) (.fork (leaf 53332555767885) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (leaf 58384685) (.fork (leaf 72022507970563) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 51944013910) (leaf 629)))))) (.fork (.fork (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 124802288115811) (leaf 445254361817)) (.fork (leaf 62128917192777) (leaf 58383297)))) (.fork (.fork (leaf 70927023743073) (.fork (leaf 85214231765019) (leaf 15971660945005240323))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653))))) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 99513654485013))) (.fork (.fork (leaf 4596271) (leaf 4571547)) (.fork (leaf 56892171) (leaf 42336097181701)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (leaf 4555235) (.fork (leaf 452368769771) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 96218475782191) (.fork (leaf 53332287332425) (leaf 4210991))) (.fork (.fork (leaf 70926889394241) (leaf 85218258313243)) (.fork (leaf 15935627749403353115) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 54122937))) (.fork (.fork (leaf 4456865) (leaf 473980461859)) (.fork (leaf 74225826193411) (leaf 4440493)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 455590388467) (leaf 25839664226311))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 67626341195803) (leaf 136903762026697))) (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 87421577486363) (leaf 125909315919971))) (.fork (.fork (leaf 46440415236) (leaf 4571535)) (.fork (leaf 54680061) (leaf 4301323))))) (.fork (.fork (.fork (leaf 58384669) (.fork (leaf 72018749874179) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 41877512257) (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953))) (.fork (.fork (leaf 4391281) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 4243739) (leaf 16512106102483017787))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 123709622067353) (leaf 56351433)))) (.fork (.fork (leaf 54335955) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 70927023808625)) (.fork (leaf 15976151900248694787) (leaf 55827081))))) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 4538755)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 55024167)) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 117110136316053))) (.fork (.fork (leaf 452771472107) (leaf 4424117)) (.fork (leaf 69825498701855) (leaf 88521357615255)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 8246941245443) (leaf 66526963769417))) (.fork (.fork (leaf 26941189365777) (leaf 698225385127853240133640929290)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) (.fork (.fork (.fork (leaf 460288582399) (.fork (leaf 138001260044443) (leaf 4342113))) (.fork (.fork (leaf 681) (leaf 96217938927759)) (.fork (leaf 124805778268291) (leaf 475322802985)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 66524279119913)) (.fork (leaf 53746059) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 136903761928345))) (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 137997098901611) (leaf 72022508003331))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 70927023825007) (leaf 4440517))) (.fork (.fork (leaf 66528037642343) (leaf 100615582834823)) (.fork (leaf 42414448713) (leaf 110512261177481)))) (.fork (.fork (leaf 53401953) (.fork (leaf 1228113899115955196763739390064) (leaf 16512158879041675419))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 140200551833775) (leaf 124802288148579)))))) (.fork (.fork (.fork (.fork (leaf 133) (.fork (leaf 131405532487823) (leaf 54483429))) (.fork (leaf 62128917192721) (.fork (leaf 127005875364007) (leaf 478410187567)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 131403384971311) (leaf 66526963769431))) (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 55990941) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 442032743119)) (.fork (leaf 57826173) (leaf 134702322573365)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 451160662759) (leaf 95110776053773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 16512158879041937563)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) (.fork (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 51272843340) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 4555189))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 4587991) (.fork (leaf 120406925860891) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 43354087511))))) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 139104933028021) (leaf 472235418401))) (.fork (.fork (leaf 51132995575837) (leaf 38521659407)) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 4407707) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 140204578791547) (leaf 124808731320451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 136905775325399))) (.fork (.fork (leaf 70926084087873) (leaf 16404006515675783203)) (.fork (leaf 48933703852041) (leaf 460154348287))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 136905775440055)) (.fork (leaf 4571565) (leaf 4465183)))) (.fork (.fork (leaf 96210421899279) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 70925010329689)))))) (.fork (.fork (.fork (.fork (leaf 42951385169) (.fork (leaf 66524816023605) (leaf 4555249))) (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 4424137)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 72019286777859) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 56629748359175) (leaf 100615985504407)) (.fork (leaf 42280214599) (leaf 4440541)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 53385567) (leaf 53332555735117))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801482776643) (.fork (leaf 985452865374135659451705769998) (leaf 53331750363153))) (.fork (leaf 478275953455) (.fork (leaf 70927023743041) (leaf 85214097530899)))) (.fork (.fork (leaf 16084238292916330507) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 441898509007) (leaf 57809787)) (.fork (leaf 708149458509379421723259224078) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 466060649233) (.fork (leaf 133605898084451) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 4358523))) (.fork (.fork (leaf 124807791796355) (leaf 50064736314)) (.fork (leaf 55237185) (leaf 40266702889)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 52642485) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 66526963769429) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 85216110796819) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 443375084243)) (.fork (leaf 57990033) (leaf 76424849481731))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 69827243663455) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 70925010329693)) (.fork (leaf 5218508) (leaf 140202833862863)))) (.fork (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 97318390276241))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 4243741) (leaf 87421577420827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384671) (.fork (leaf 72019286745091) (leaf 4440571))) (.fork (leaf 625) (.fork (leaf 1178586625400023222798062420060) (leaf 92919001325703)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 16084304263614980227))) (.fork (.fork (leaf 53332287299657) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 445120127705))))) (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 58219437) (leaf 53332287348821))) (.fork (.fork (leaf 70927023808609) (leaf 15971647750865510403)) (.fork (leaf 457335431929) (leaf 649)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 4563499) (leaf 4522395)) (.fork (leaf 56875785) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 72018481422339)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 117110136348821) (leaf 4440501)) (.fork (leaf 88521357615247) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 4473303))) (.fork (.fork (leaf 86322064891931) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 443777786579)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 138005287166179) (leaf 123705863938201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57629541) (.fork (leaf 53332555702301) (leaf 99509896421429))) (.fork (leaf 4506057) (.fork (leaf 120406926254107) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 132506252353737) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 58384705) (leaf 72020360585219))) (.fork (.fork (leaf 130304812884013) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 62129454243913)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 62129856897071) (leaf 16408563441617887363))) (.fork (.fork (leaf 132507057823917) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 1105924)))) (.fork (.fork (leaf 54499815) (.fork (leaf 123709085573321) (leaf 7129))) (.fork (.fork (leaf 70926889590881) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 458677773053) (.fork (leaf 871577492225609516479219892256) (leaf 657))) (.fork (.fork (leaf 33538661785629) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 44535120011273)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 49259331630))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,105970996679979410755654,15575365796859976,868114404225655702935146586,65212574134726567180014444449911,127596536662731886716,955101107435453978611842,958347734392426859696259,4377205967072447507495891913149790654604,14383355602768013,65225454111869689598231128936593,65224772192703983350294616576163,127596536630518583466,116292382422731106390187,8451416384296620163979120814,8448998237527640862274719920,8448998237509485726276882609,2520761214370643857659362973193361171407852240965830,38133178422389894449331625460338890,8451416384296690532723298508,559878120757257931113495510918467820,65212629745314269452956480934132,126803903128046244094,8212023098997335974059544839,995061060593142882734344,8313575523995877288760840466,3822993396831870252159535780115,4476666847251496850742610891028,4476647504438383016675815592213,36775956758,38386766103,38923702552,45366939929,49125495066,51810177307,52884050204,53420986653,53957923102,55568732447,56105668896,56642605345,57179541794,57716478243,58253414692,59327287589,60401160486,62548906279,64696652072,66307461417,66844397866,68992143659,170744811820,968393193505261845844269,971639856491031745892654,1895449268527,1901354979632,1907260625201,8451390126077147916300030277,127989809984170758471,70363060031578063471875343061329,15624128417436001,15575371702440290,1038482444534174224814437,8507328170868614942659023232,8451416384314775299976958347,567325449876820817689173205617578413,303476245283290184458277298,955101557795416715661747,65422842598988617373563435979194,14334971185566139,35977850630873488849076213317991452792426949,1761687081414,65232436786385990002377797505483,146312696268,170726461901,145238757838,147384996303,955102134256169019085264,162678575569,54766539218,1742373333691410145766646057126061950374356,281811021314179117142555161706762605013,329669071140211767414142190870798504408,133426352601,121467850038112489946,66777630241081226288126799745500,65205003841244140372122434376159,118260847290719539681,121467608145554379239,8151543170090469955816231413,117432083801528930806,4481365608974611475797200382696831947263]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 69735878041600729966360020114339690233136874210682341147036328578535051496660617319405845978185106127115654301811464081534059401418224240211704991973978918141505301809612808871121255235540376862479820396392290007974548042229525370371841117040679487521692017111377546047910362146743468886686423538613531317990641597871316496204034213333167795639990971540769940536568835477245625001771886035545598218926422127807958565623038238141511856539488484595664077647970348081284086499381350314703740231304585591931415924494952353773567693211061447358007970013336667184086816741508715085619766736838287229650013449214546967479549677095805623230491447135128877559912044545727286462138278010250615975322203412017450793846836988766572170149773733671000194450141293417227319793794608236280581153952641059451780909260639575145896779654549204269678901160671665261694933437214560941522045610863017014710751042973677033628745987907710052984868128525056437367389436820827252624898820612800238766222167298013808854338408330118181606830557068201145754633634794027518471409786066166543709184332535931300900453972215584815711884677863997085301205576529725149740344135616563953053296736782638529335643201542399158884702449447217917706733659771110513504781864432696601795716929724535203487835899489347600696908971414569138612478553165242449215418841094028783727653373807333899159598204442792478033384297983339539495220351222734837631671483269148768030401506285742810919801790104934677266053743313694973064173566292666763778831206893954943627370466094010828135890894699115460887598460243778233588705185693672023566584152978198672883981684501462581442556551976989418577210076727134199207388183558330189366009397239629471336195516745578422985547787404096209335699349356416962256497877574645267655652673805600025477048544387556274874788467139816306046740899676437961443628154904684761318771614097960611007334794721161606346588473275503989765242571442228249775137080012619043012868446419962323784759354171589212071781481600596747852425855484878854138739679574706307375418582599932390367704111091081510525918533009042279919805636720460354973143413105775023262198563845379490960617021231247423807492425516234445860893348684501516171049039883180091415023546106612419463804744712456439711158934149587963733675032903299495877244753943841263864516875327454571354578981434830700886896199727180381824822826894159687934102518042221671549796365941725759281602757315945086992105923502473726099751628519408940210394116935668774124751486060532770322638218168914543506748254283004606497575562480409395823296607224615016656185935663458940260972818447621741664927263636463016605152824766274757888893260240000305303486494444089503375454632341488686446338359927530594770392935774110791610027917689902859292223302668627396627158486397998428551553838498852797255233181688716467785236551357623705766900637540170154089865719077086634231430421139966091011523641466254863760096155892282252215555788588838513690707884490025946992793764575828028978415267407538521057177343737274856907952860270053686947503723426703580247205266934667504674446349438370659107048631201855548556102)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [281815159004974887521045105129060307465,4377205961605675264886958593551009681934,121503834853592470039,244597424051107799771622916636940866085,252573684006177816238196290913606439481,65224772192703406889542313153084,66770408035140174480832569905733,8153984033592630577723019848,567244319581955947308330195986780772,106551312390378831843992,148461097644,146850484909,150606221998,17336340923218587946995464734906948987864819886379254256342,1840079803095,4511460428695014610265973698532470788839,3644632100508856551023087981296,15324652449207028,1797660381943,1803565961976,15320253865825017,1031704150026294503215872,1798198039301,1798735696651,311057201673539447808240220712296157965,150605697806,148997968655,126769088193474859793,1846523040531,1852427899669,121503641340619854614,1834710438685,8153961316877604393518469928,15223485031093041,14682453367886643,1786386158388,14682447462110006,145239020343,281811021314183953288591506789509632824,337644682622688423273093138116352283449,121467801659600868154,36711301405308683740428626824088936677217098,15421421283808076,148459787090,123125328636371276627,15131114779874132,69235813989854400959545846600534,119089606531404501847,126764729727234610008,38682501290526603175637321275183071092642654,4721985020816235739213540194724495856482,147386504035,70581075010332554258768285504359,1051739546661867618931563,567179788214572678761046820105851763,147386045300,309730488805481682230601140518833460086,122688934776,15025548778312571,576414167305527414603870466802520963,127197027064102097796,546815377375663097516030065100559254,148458738583,311059716959742275538589418610991174555,14928779943711644,122296565148254540701,135573836703,127161046494980150187,1051739115552189626389420,8398524109233535368553403310,8345329897430965788102202287,65661221013495391442298002838448,126372767029025149873,8371927150906203168004215730,66532747726113773760635432178611,66750630008731279147534376866740,4692738435204877347167925724912043529146,1051738754028333201691588,128386126751916299207,8451413137669663191098037194,45110495644783211040979675639321547,1041729071504341245629392,121503834854666343378,126764681347112178643,123918058929422537685,4971874301383395579727426819030,124314230557874656215,8451413137669733559842214872,127161042247548441566,3367337155829698736964179203039,68800059097207241285037682955233,4736606528769869814110629977566932472809,88066000728069408861265608118170708138271052141546,303082807363423605350829432214898611180,291116347530664348959679488703600464877,69235813985132034476676201386991,20402607091,8533844405090736984523903988,1870148244469,41945271053836209382297112546186231,15122317612913656,69235813985132070505473220350970,69907439983678096490954147075068,70581075013579235536047716537343]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1208475593030949535242017835718336929390959350647457561332680717023383132069060094077318160324308236190418747874050058145400717322274743800466493463501660415751897567014348635246409996974349215018794358935946321202796589327888085819682774563303649674078405695954970567478095039883340368805328166427482513105950537508016950066101441465513601263471909189388523346843434378959881723134519081080711795640388265911847194012695907082800656416629834285859921099486156393599171283328027851212065715839583774703922713696894187366154768596617026479871894640590598420256082292312775043209107902572453785246389797529652952194240450434514059459763795359220884609174959337621047322683959925142056850367651045286209530961469890684223902313379007860218972640765410783107113759603673676951573597892400004900483479076535518520174355554016158516743546856275691025456660259112882804671259505725615787548326197024920147524639584968583628996127691234430147419227571355343041817475172121781867695438240968322802233452570791997986577818419817516442396535197363644004086258258350110543452574780000235732354977793180664941458393721473977927230776943149104149983812166280456949956339876098777677597485443068641647142969121383330639423621107730656400148463447015575972413852427737010090542589980147889297669181906365429333510313981491020122285059895548340653968857523089999601687795011535238563763975394022753179614882017133264728131155103617517599600041521819251387444709175088260362727770210254622603301298502044762058830934010638345381269543774937516808351473154481018601696496375258800477469886383286573799717636146755825037791333124528804339647219982274367765222295036085387452593504461438398470293165541722152355561943960656123509726551926651015819454931485866198557184904133716715034604200975285527254654810853618590573445060274666787546198287961916529113466930351285001002075464524475637136481807841215171927615754618883670786117265177308766652620208376811203501615409280860012288251038897509892719715632563575828615206849996753877688465049380061056696135322676090801190916497367881417733539744004671291940836936023492841799982749888134266079553327422011373485138031739698318401162545068549072846642359583621844234692110937520307567886966047145235786215997842918070929194255891943843831060993778301607183489654032451933150054936312555245851717121125559340468186819399920862984175572592019495582658367613672243852947957935065860512954702101654045253490973921352862685879481256277642709132590107287194147096204762952171663086187644001460670380356331375800098600165026446753290827506656850712952495094556760298464286793274923946112594024518408088729203436825359735059163613943424685446533276527262951316636128526443585901588083048666250275967054730609901882709449613754684950962850634310309143782804267543618615960558796250219166349036278939201723978602507197090532438415244465359525036553806944283540430266540242857310465280440526143838936140511773095988030153058108441123620162540806920546624428438196153399255021563109669601947413654928385965417698548607553053777420608381425756298352557517302342064820191604977275956907085926063798885155074297651018120102844231820569179456179461411687448349427265254398467640949)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [70581075010332608579074835452928,15623750214063110,145237971982,14981562944295951,35536663516926800410117125085893648,120674974606304744466,69235813991036703948119510979607,4736615763168766612058005986942802564122,65443336313468968690506807743517,135576196128,86176732194,69235815202176403069772645078052,549169008486529847832570688017601586,147387618355,14590089022247988,303082401606292808860307489078749959222,15623756119839799,54762345528,334986226591506927531424716490396046395,46710264892,14827588903343185,1045270882404120682927188,127596536656289436758,2047303558353575475705379100190985248478295,534384122227818504825750915727332448,546815377375663098038447621875536994,127596536630517535847,38050785728366271037101402263578884733768818,66769729827755370673865559741556,1822360900725,1038482426519775446144120,69927249525980883532012458185850,8449219597717706340391818367,536274031418560285450951631487210629,534159074525792816249172330733999240,7962950731998134565216294028,1798197318813,142011307194,1051739561584473791108283,576495316749756603471949587488773326,4646336825053666954309271387596708222159,116157129663065461970,37484250259842012524943799266415851,1845984662765,1038482372476579113145582,1845986104559,546977864433459540506284932137587955,1857798706420,220668398865741642719013741211863618811,117432079554097222908,8098360459058013285002155261,1031663868564554741028094,244597423456874819511891398246761239808,1031694024579704590013699,188762951406608727174109169737261257988,546983421019207777721798726747526405,2308641085631612934034811810755975228691721,546815377375663097498015666591077648,36843219267795362675362925625846749343094048,65442727014413161053036656825636,7932994252207748413214790949,8451637450077511537241462057,14836409692427562,11094076898742482492551042192048871186576394034703934307136281089325,91719353473286730510030077270959632188551960040752,69927251863552292394157164565810,311059554541992192645243296406311114039,51026462678608655095074229082868519519081174947301046876214620,8478225339785099276997826629055730895489860369488011998501421538077674090859000013786637840520692,309750430994209053613272871868728939437159912959]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15456685942798359175692303616134267404156729991282184256864698904967298625121729116169365710650249923384266748259909542528534229635205493765640277283522731924280865450681438662573594726103038022532053845653427727576099363848505792330242320886892117076056404092427912609939614877071333167059564238776316792867385106116574734223893701890418051823566503548909935912550334757937164953126544309698447615387809176546043583169245341221169192655156622511663062658710461502391654053268018308801792205134311059689215022254212013936524160933960541036102220063979554883803977489664290057085395655564256409556640340877268385313531464013973881154291277658621673729470783027722339584971210292334090029141688881435158162389472489817670314311732502304278490139895388466117755069328345817547965580613474342272295800562112051278662378568803335828087984169342164958413721927438664938914779786833258682615965814305399859893026501570247139364586276265497240475580153379828107268566584304651307585893988715511600003751744999173647689819596759506374962717850179999203342863036608991742106952164357150081624634282967554269158726584611162585260369699337747633086751707995329829866476613125058940630604781284141434563726102294417619729247197403299672133509638415676395063592788065534195872914224285174133298622574365307623235319794424079329584145094386703692475347115866004556210911542797267429999407363812966591419716142318655020799386830144447839949496033439375413276083488241333225606832314019052648623095135884602832584349409112303079373407530747485879989081872447083590351522677783491805624017821613264660406735908663409494240609145668200954720499010963543646454175037954270194908623796869164210322257807628954490449711781447993951287721124975663817797392389111972736591630690222584600467508841041957913163065893138574007035663915348336829322885110049692374380951198099970386022551902092979037150620777463664592599836911073632298597708324445579578200488127118349320216125764962272347580368735591627258895202290188814565025570143103416273467266222959548732587313435234772776449955902675314880794717951512677579467924810884557883470585067170706473353712665590041245722057434799562014780611173549579189959823357741969190838388766274229271379962843855194317589102132626294747292220607569588376537978721425382059297535686763166172547650057935949198060998253169100381536898747966395705064194785406195725941973469844451522821012404906090899519480795015233996880031661653674871468643700101900585577155039343958370832687995587450033186782621364890544980550092818439877750996120285036063648846227263606526412817488723367288804251760272243665024642266855298603541618076871517248700976039063904033083192791445238230307399980618350674231163437713903757462252199110675438309237489766662474932284063665886173950873882372192134229095017926379577649598774947879260916741246268405111099135430982866838994388622960851107038885077550362624571205818599153221529818113600389105529030786834985547762860591231282297550286456002075175849810089826091113080003521958841566364729)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [65442698000193490301936463877656,126335402425901578795333716609490263884017188909022855501123943534060290764609755245811225,961890536075294134081054,4991683760158820886944415487519,21125782202617837275081437944287937717476386367292413516,66769769722307417956628325045842,64551332811331583524060514063961,67225283297370470071189391906400,128386078372599273064,67225283298551061691906803209842,8203793488227470559649306261,2521466896015238504459447028699569189239158430865061,2472506591164653256699623586803573708080684690675367,5358039045545741793034449819321,124314375698778887868,559878120757249813249022404493907653,2480179474760683034263248623775449149475219554014932,4338039321449963725856814864085,4337971620718603565688125331158,536268841294414286493359823892092633,4393114347883841830673977110603407398622,274454940333379726998607589,37971137029051781328765050830296806,123918058931033347816,4912455596463784758257938601705,303472702211391326654404334,303467979844908465599125235,69235813991036703948121926899444,4480847938865397509985315838712201975541,8451637449356935600889206518,29857420400348812579478538015905527,27585869709377320450984302746441466,249909548939914125583305533325630412539,40891873363221060489675868710016765,37970849813664483375029323816408830,37971156855437289494456716139042559,34400759437766595860423767918647040,36997363477330665144080504037938945,36997413008230420575052420924675842,32291319492581300620417374741436165,38620193939783666787487944146786055,2693854246634682870958395889419,3644650234838908665829292250892,3248480404358026903089244673805,3486193907448908483640414967566,3486193907448872446047302981391,3644650234838872628229737813776,3644650234838908665822849799953,3367337155829698736967937300242,3486193907448908483642562451219,3486156430305742534773857851156,3486193907448908474844321945365,4991683760158784831759117457174,4991683760158820886948710455063,4516285765982939033117445461784,4516266421989107470946063882009,4516285765982812925730270484250,4654951975344502349295367427867,4635142516864261006841076127516,4991675297235325671585865275165,3406956072347351475513652418334,4575694797429831507103957063455,4575714140242945341170752362272,4575714142308998702820923479841,4753999269073820613670764812066,4912455596463820795857493038883,4912455596463820787054957565732,4912455596463820795857494087461,10750244229500660261384961928487635270785046310,8451637450077511537240413994,1762224019245,1774036621102,1810011363119,1810548299568,1834173503281,1881960847154,1894310385459,5486784809631421341623958738740,44785719597174923942692205560665909,44461201043516497215909049540089654,44785977091124784314196519618746167,43812421430149504133847051557017400,44786076203709068153779755927017273,45435113311025921607346067968169786,44461557650050641426996599906441019,38803181887362579871762539768573828396357436,4736716539004507844794726368940751525693,578212002633638396551788109022762814,38803245693227757678421519636638503999543103,2918428407213271075427887035313955492239168,356253467677403672176368504069425141569,146312173378,146312959811,5397653126802873961831221794629,44217812128272677170821682524657479,44217990394058842542234905365321545,44218069622222537542325996582737739,44218049870799285927118155486926669,44218168734806821381909232891008847,528804429274476887153904025895802706,7883151592712914041070688085,2836696833287068037537697261465655518304087,2836760639152245844196677129530331121489753,42269433000960491897992718200411995,42269789607494636109080268566763357,138791065438,343618012935360884847644034714212702048,145238890337,43893293574614250444038526504081251,150605371236,5556109451831402637018309695334,45515886342906384077954306606962536,45516064608692549449367529447626602,142549751659,43081085991640702926038158618204013,144160364398,147387553647,5437267208060006130627993769841,148458936178,148459657075,5476881289317138299424765745013,44867027501375695995801217406474103,148998231928,45029366006368604359283886634178425,45029346254945352744076045538367355,140939925372,142014453629,125539552712201344895,126332283006326478720,69235813992955435547764557420419,554279670540058541479223159622309765,554279710154139798683449550432212871,123125328637445150601,36962998660951939142250800645802330245306252,124314472455802132365,127989809983096887182,8615846824533484254498002831,118693294010553800592,119053577582696929170,123125280256248846228,36843219267795729181776880734129774940723096,36843219267795768795858137866298572786440092,557849434051423121280177462063503262,554523564621892117937061686239762336,554523564621893003380777224298436514,557849493472545007086517048278357924,561419256983909586887471350719551398,124710789224084608935,125539504332078913449,4586521565243464228630873813984763254700,37687097604442595086082920366239625613776816,125503519518209742769,125539552713275217842,4601143073207005451210001295472451393461,4586521565253371375722615702271308928952,8424816474508384708024342459,127125013299914676157,127989761602974455742,8533633080181671171888519104,118296880485785016258,121467801658526996420,119053577583770802118,119089610778836277192,120710959421247789001,536106255205041478798066194369845194,7991968198422224904444123084,543245722803021975134784728443492303,120711007801370220498,120711007802981029844,543652193074331871110774166021543894,36707063117466211323382298278714298566023128,36472992052585609469737219363277668569782236,3049092192575986951805936803254530428999646,2967424424514961720574726897470906058250209,3010980567480841843898038847222172389316580,4476666850645769824497083455462,4476665639506340921022762555368,281816538773390250736617320422144317418,27422946905149826026989548906584045,38620203875945421084112486671423471,34401264526975211570229864595396593,34401264526975211570229864594413555,281815159004980933183323050757121480693,34401264526975211516177872167639031,25962752021863695186934120842270713,38620203875945421084130078857467899,25962603507745050052967617268815869,40729594281769217737377141439010814,366887698529956572476976893442519865343]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 156221881273162809760636442108946135832708673172187325133351173913184800153907438085307415217332491066202772314650728172174590719684981405733393637837469374563378215941641845652016940360038089219233945829053925782325456139830160336041487023148413052790798685883401424453839075057294007372283807320855647995041946663346267151354289232846312570440190453486501907095662422666633907267764708525350005199488639873596135319108376049240297083414127108167410073888613692688025062085790421914576218292430666968318629999302764499637370987702945920136570059054571819712497676099661855165076659177806990415453172927940143182895729946889952002386018275094990983219119477624644774467480356216519229961802285268260717985315188034250569441341611642130202884013817192621827863677937034770513288868026034132085594647218969525883648638286839748096175407917914302323768983083416738829931202410484381839369095944232206608273996112429845559982925737352930238085156004740477274618028176402717993392781360640343372601134284773907794571823740532949318148443301416623793954737871845041476173701725011375074197574834503077599002718486694319692416469570804571946706230970441051952760950450374457938781215116307977759356753170746195835411446683353485496092456536066299381753008967413140859172604262982422595148261854555187260434675149656721478840773136572706876572284655312784984664717743002424693105388830571350439308799518417215786174051982577554840836375616249646694935163275665891755980680098835382350284210759768585733611632242194046625106962792831341159280874864643453202243419159503409015689807008724992337989970955123706804372551626043839022357371399277316324976852246962021262807232943176199200562995414488372352886272279231536227232664645561899740783494268309970346174033758950253429227351082000435672706433213362291820352797367742433345984780049503903042689639576923777456283628908736641919091166356088404184840726390848138623248943581354433252013570586611797424212613978908152285130514045425941130039332597477669515212725144712421063670339384718004654160801327446679587223301454345787986926268914609438468369285723463881243219819315067600754241471826497657271454063833276458878062608554745970726624247607153965168790053616988691520439472004369940777475515518829709591887228317698859276704408093573601342464876169521908482279100930189844714616344677175082796079898174823053288254078676911391024865857574360925548374923088323411924022009919240863265699409238726355226621411685447211861668556974052397540781555207477821722923018582260219565169002739031586879560470536963254420035966084440129539958655964829432447166790428995405965127857223038014110509999237773910527171139136227529692377791400987634683023166877708809825957595745562501014688850442366298962972974659674312202390067138990924291737178197854064396909095037105198107051639380474839005868424292375143835262688554076296692390573669027026427131914822271599620174191792000253255512200220766554053707499156967216314337570699600538959740734166554434999407280911789845081860605497876663371598747767160696425397545122059652120796594292713389908067930985777079365577530428205255110626337706214929519309800951685336868660762966930539144532993123006018345073557855562880440469876406959492512331279824055801639056039999380258598428306695625842019204001018496382291651852283393559455729578931523097726460678337921432095479944886129273044777814289212601658326155952364940736020816365650191270141812174764028656864735922472451530205882682718604979841999052216007605263561700639502870970509436133575205015876447608508783087578273148066894898997358418100395611464985160144507949640061387376955040189141480)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3005544026357473576047363135114132470994944,3049100169323353699370675084865398802061314,2967432401262328468139465179081774431311877,40242806535668758144696185444014087,29856826167367814509814035403675657,294816711861425430090342651669835261697815844883,536268514478243915729428002826721318,536268841294414287069820576195516461,413067244751843924883012534374472084789309273351767702607149242431,2447661063330048512720323292452462393105862191323201,2407469768303428076839559611747699690166747995936840,64551319513147405644548123236429,4393631044447306821267556670860109387854,69909253375505328485190044751954,8533844406189608695457749076,8262774666142148477591558230,1372732979489838561753314787516520535555443749035060507623659621,576495772311708179106422151288789094,69691375927705657841269740214375,36717958135058180939997851072560095790471272,302791629366084795840906126391521210595425753197,65442649639618210278676862441595,28558850972219444088855920334706813,1051738321682768973371526,38802234160703069720050854289918312078743699,8424816769656296485252339860,4599149231114205817874425158196218927259,8478009210553279853588748446,567164715056655078543100153860987041,961889959614541830658210,8151553195445514046972729508,995061853231101384693931,4601143073207005451210001302069521160364,4601143073197098295116248308012542859437,8615847119681389467405228208,291121621600943313329662244648699140275,68344497162750221343874805242038,36711272116779049321689354387828051072358592,7965372125988961606546856129,29856974733472189069246165476153539,2528409028792560293320914531654972092028877904386247,565232676908339335781865885956937955,4481356459755930396146737506885061155052,7965365632212632336587397360,35977481770104668449321094406041303607515379,281816538684202956434923952141796219125,1051739150345117590460663,7965365337064727123680172280,8534839054684247048303483132,1051739150345100408494334,11419337390112333320010235333626949598729345280,536331471165347983835383558224058626,36711272116292271491197582010808023988148488,174749193822650310097150406308519949727521050185577774815505,28558900526089675608296515823442194,572681550304903623136531133438466332,35536604094595250968443156842617117,37436649112988118011012631721213247189260574,35977481769861031799774488034230878253193505,35988370805846138451123387977271426370607394,70580908382810644895949970020645,169727697506921728577482443953664668052730726462192124795180,559878120758468183801602772959041842,1393962083591657975272665940582864705296692,366887455121130308600791643515655133494,559878120776602071095822210579634487,3644632099475280368362979760440,20859391376624502554635070869284714435113538897453685056,44866611522087620568610942036580674,35992595762466486037411283808134882140461379,317876188716927786579340570610501642094374197573,8425041082045989695397927238,281815159004983351772886099363722729799,8424816769656296485252340040,8478009210553350222332926283,1038482426519775445096782,2528409028792586879828020804264611643439141963798867,21329316766639131689906262615240705794226557769920649560,29856974723800044138097053927774554,171395052655384886308942521203700216326190586977219105626461,22068053987224314990913578076608863,1390409297976709379806737592977690756525846230651772314671225190,123088908409454270825,171419572584037848500847043611408813280637241971857168931183,4601143073197098299838614790882188073328,4482691348861447499631096559309519952244,529029348126754341461529853692057973,64571188210913269085731784071543,120674877847670692216,8262800934485543349654034809,124710547331526498683,3331583600200714241492765908199968327780915612106414357214595517939554189439928265670236572,2464468332159333290649503320223634151472577061689757,2448391814148713963530388027551967080981208395520415,37692564055630341990399714064117582786501028,11727542116831542474377520263733115443303361386071628804626657155498,1404269138608434763328838785127273004162140976455450379740748209,70581019603985004606715928287668,174749062826795983880998174635799780734687766800742930815451,1390409297976709379449925669801200786261274738145283342499682788,37078542594657232066190901764168165,36997413008231601166673140751899118,15655884380391333210410804175042823121520151972980905497667576983598024415006280829717818436311981278468598,3477204178579324912913824259215651677513356981402796062756628084302610321316946192558561791]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4212718138017272841254664078665657593003464574412680599479542699728203371959960198964374456014631455344702917031027108228505501455136799396290594562320297518164637238954697578512048982339266098415428120846691704577587058755742357428172471963880105693887984257341959685762125880403263547013750901942514578649818609227496393862633394017356928141980930606049451737376264391927915746406533833602014752584364653658740325360445528020268935165940725450084577713854288164686844074444643097022031265203025807473635825132563246312705184264053636873005685230288964480410487351151376099512781890160904957954896160217722775423272238669178529829789541297986655260176275149288815815143214028015611798314681293408786823350596077243233773981542189068394310768183908526955305447440709900256716616110412440863308104881410018801765192802136540304518402372711292051413020475693330987909327413619559335180998277824371388541446081767166354932932421615558004434614407619743105336077977437618418564823041451841885645714884135602555862414630194003254459271583588193155680018715538718491967001888591858438294535190916675880013075097810867784882580998041974090947272778268934271290991005828169857850651823729981199037001639447491339873053785108871030590512371908452720355335871939070804188442054555919301314844094668557785569350958950857727090784220765405841711806490297419333419433218580224479419589860979907378498326896045210768103553531619398050840833116303495429792851467305013961994888834719916503641667229030205720180765659546455577904324298518290037746207261042491729839899484465717790718641193829763601636708991574586286236639140875158889696291299796446951698339766482650476733493593184579861173859461793435731978745620915219950405345619124498499417719549488390644611494987750383949336101921146099380217709203977319596961282853666521471426237142169796268000332473648079194452328439560581398510830078053987458114424659911720610088876359432007282203675404347229999502584183591052590784654214429949626729271172965545896728555490750101870234789591022395005314967100126092042790805592968473872395354683850443359300119261316013968045990579577300715938328622428794936513563421686162374922693222033627181598069401767619174304377546122294752642022028301881741988468686591755697814074257106061635097901501799752640914222014250452938552891849766263396040803658164880706045795330679360768113111499640294884980427738251351701351840065662111480331644210212895218538343976732556023018841852717517325286152502777813860822991859545900280810858677122147098598082543446576116409851727461592077653696598293188372783329708455726579202461817961053190750149488127529559665447556162150762739087716525206947498481789642345835233923257065540027000046991187854341701918851753940507709902972331328584528040748523163931382087644111014566207093211740352530806468286039690276739301440461190790809654822654937937683620048992399329470064778489666201722656988551862118145096598729953297743161727501748658522986444197665146298265408182908060497052679112700870375589785927826727311602599727443677689086432247077462237719040016131345296275725016968767046379795309330269835102618496270388)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [68632568400292697984452946137377525350704891976800842779378933866113102154475976386372914557682293284,38052048783975287767635836455197222,1041729107541934894619175,8533844848983537246489582121,25962752021863695186931921819015732,38803181887768465757996441042413848699214390,1048517509358860717890103,69909257002875335211928843459129,2415424210763712664900197061250953437433021700610619,294817087559744044396636871868980779003093817938,576495772315336434556851234006440531,8507248038050211569595914921,65252272841234244872074148289238,317875807620612739461870179779931298834109831895,45516024989776326962552958299151071,8507248038050141200851737313,38803245693227757678420338630653635521321699,19784839833922971283777478314620176009991482971875547911,25962752021863695186931921819015947,29856826167367962137818616701557516,4605853698745940261830270619754900015180235420645019444628330716985431868111621999830929795975289466096032565,1480962033854423930632692080680104357894967,1051739150345126180395846,174750142718664865196536568658244396543790784872614413310806,84777220679661965473161648715970166599701682559833,88065599363656497039119939589581803393927530781530,66797440565925106888756683447136,4646863663891627600460940204167673256802,4453450136612995029384771862193160887141,124710595710038121319,19721992341941900602135886924668621695033582121543375731,772093265747469669173942109126540552778018085405069002930394391855149652859,11727551960749243376628472525782146136855539677496138571878034938748,567245862637950685594807562069449599,69453621983519532791358161365433721441208049755963700584595166218165361650639911210244654865078918022,69453621983519532791358161365433721439562545198642494542440197035608011145657175344611075001730308999,69830084588663111035663180764557494438339271652545237399855233863593442217037130247887896720763206389547997338356401937315,4778965206942097050167589064541921400522498642152738945400956957380041798675223834124065411945219537366345147688324931798677167043,1444348562813540987222248546144684873800524320831727779508976187996687828484364547016064599082999114226194370493303211010920011958969912159504210417785815,96928968401672912443929872942609011305738173475736987206634838953389620037910814986728504169702738933139081116530291102085520492310347294580686970810435790543859,230314127197620404107626341709467953973846643231950149656331960656313265238798910313981060844362751]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 67600744380542870326578993221108789680094592153356618374513229414468230513044048473732507734318102929918728248346533786642042672912830128300604223435892427226703674564450386146084484164137517751517875737562241620535890976197953753946925689642379450480297890078264104999445714674404845308100905104647764559088692914607957678799787486356257923235728112857233828569250723095769153511338359272275460637209968824834054107083264732886784369284907833561759344188445488567558835737022523890038431708859673667759701561416073757392325343046607672835471575127490080650766667056491935653139344318896854344997988386651797144976227967757030299744706603699393531423165729251044313569616096139098851994453814055728111861513171673331220947183667877967683149984488808340110929571659515770238495920495874900481923373476555069698988349133826122019501555339528824683320829293690360919141203906461981960614020937491379203528662265151029713699984323036020465271386879564442222430127834686380104185351995179328985486513701660892276416299956062107252917869692276553729838017558025850809186510367617408236659207404492670901765529136234781391810494399480196640427007767258905016619856364704782618492690424011358322739279642231971845461743342350297570358247729478438611837063107880841817716913269834680196375361489354941649656769102961302529259887623641902146232743074969185955771431592651302121937443260481937409282097552767054934581718956343554605533969125041074634016622464365164152653869479739648209901382725810925882533519953920869083697455587719489120352669812752604340404971928319007036900625368855207540969028265695880428338602050382171076822593808709439143339410883377325935702052222345908680341558893269094103291664917914577711553591225157710434658059307440388394169860090084275840572359146592904739611445208400800376893969898430170417653872798444125113229420073007685900446603179598370900049460963513072286009334672049725389947539632216615410808395075896905319306736462873788640577977573413111414040809603181455859699501906335222140631091913752016414010948860346581583791762641917233356937760056928603371766170110693596803448594746079668091687771693767457312370366491202474460870775930972839101432228146778168093565849723990580088717900169056241244022183513112666235549831931817955064888325057134965232271431477334791963391811781538176420450155859659774983736620583751431907295246526568200315846668942257051667485738623465944867859969557897642192157890910589122068946760136916330370169443066426543660430146240341338456304515860402217899336583644021530982436640732981446708212514170086163948765316339689231653442507096674297808713192638457556283198423164606131835471491059011175653950822178258830007421651751153135587804869598425124155923831834679814858624776364172837270961765786103492716004831648989900213764610843027836773620126673519156614772500587372188)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [128285798692363006481220474497046273315091589858177701101882876831763117641627024142314489028874484614745398396,217604701989407048552854537610014058680566412011311262910958565996600261284850851343646692779072657,562238000335197785867952956513049318070573286897750206666416745611743558202790266414993518169827213155557,37212347230032150723200470083949754207968577,8533844848983537250784550263,10750244229500660261384961928487635275348450681,4605853698745940261830270619754900015069807479096370424029369142424027773546818421104041157207693119465823720,5437313155211261957642393886185,2407469768303454663346665884357339223562613545868778,4605853698745940261830270619769723212737429759113982188797726799545698204080490505927440508428859611929484779,28485168604708985165211330919902380859318567118893969936297486651795778453524824016463103303167]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6546248458083220980284678522673258072504192983951592036732288337020000147706810393850624283207664898756110414511053870522179593839353791083078095189691393502776488343068107864023086162372365615574142372953930244166351067807993787360887385816762504706590912922799266303576161314492588607983042439860496341375029385904799476632882909800924623702418211299962172298717231183877637314343346382995516591817531422147487771808655371664912253484745458154150889657140999903509613649298422319763017310130741369777457637301205595617709250216214933855413759236053107076670747277024159149167004325999218381686056862145064678874803568709282509766521408181859045092974424541175076363397765264711063100620472140312185283361411120641499985830682513296963911318174731832581883476956383136674013931387520055206708882685663389760202421729953352057926803764141270029045872270168625519684697731335946093656123486623961276456406484231311878946482627883627480502370243971153414227928619895733112692176220914770392645846881305016152282810006686768723919590004851087717353769653768862265993159056106497628281725786796602404141044614103421532273359797452526715667869267544293207790830551590321449957078166866573516349916586013257994101590744006682308105433611931901693306860739669592116396883684006482849903312720362769611507520004234531860654853977174972677179044793008513361815190197661175806931109897646755771670183336328411764323398644893517447789514186643838154104667076686108297941176549911363663980300905216694476145225253234142143511755129624831146816921490043332582325629989715317717658966223764122628722046151031622500188072891531250293338637466703992774507297311893352442464779202021339111924575994701205789967466949438222581636692303363051874673001746735732432420185018336880090365513970130696346134458527032786342433343713961738946849697164058444778955285952997100491099514475847111015886034710508321750015152209882194505646931785453368018107725074859099214881779885851275106174370156226987311719483898330168499522318615533431960710839668540245283679648622998397120571857515993626137754158145864842933464582435889404737171713712160627092482757899247115154415853719627144359485267574645574347766594912534694809684679468121794513239833844054029758968594413252508899190907558648324825516259849509129977056031184268766943346119926093349295117575831330623859912912883336640654781522314426219479515650833301116419517625229587459708950445262796259606939428617442908417068197435000949929494188123888020477382081235135763180361165446668998770518314311516599361307986448156163194170468428185913624778711088584758399319543470689782780538697887242157791735440883307839501418647464518352950917692975383254022999420311578167949495724139999745054059108769471163698697604304484)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [317875807620612739461870179779931298834109996617,36997363477330665144080502691765881,427195299571009310696351603684672735557106281673368787184341186543998998413228650897071,165381917299370792022037879347775540821796463930153667501769,15505369208236547694168006496755259641675226299824452497677848080537954132858141256452651289723759537266413,68632568400292698470209101136846840584786778185760523274040036699225614333124401006246438169078767504,93319546795871265830134318515882808129568925729616101867436565831196570,1845983223708,8369173125208409307160059806,28204924970241952619083219975897012519678650714655405347111109208491957160693993179882614530032,28204924970242108251796540793815030857228661473816529995279125039949455674808128325518404722673,1742330797097431199743749095992111565545459,70526082877690799105741753668552723863316741749389680620362624563362694862109527451783850808140886533805324525677928620031]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 220196585659239809994964150819896424970400692761547228629605452962784567494673389403774823368628202993330038147717588372834120360717951079076017642720164109289096141857132937634861433602411170956540929672185261488379650921125758897450731485725335143551405445406762139321100048210606602386181338843102896746421180855625739428130801460546816732563368967310925765197639438667939581395182338826557602033777284842326362327238062220476399692914716064387099358533948365565109864228591063099345774279397842652613328313200518073652370397541026410340731166193971835491330237980418417937854141597284048797517463537963570426863703214824049110794431035695764672802274377981946083569285658660070703286303158407177844196572794161815779823269820651616390372715686022791633982472347815234057664422053322229091787040852752598399675169945019221419061728609043040310943536083087208069892635891272102545022043929153219049207355369480547324682722155169849308446903042992462499463516772431997663443740622965181896102336202700717023927376858826873919805263878894149413122328192313130023527735939250448451430949774853727167986954388631592989876768906165102320516117220540145430687795689261320753158509328904942247362764153222102793734407461003704649083108628248439041703043511972035127227329642923737611090787809602058341193570229953538079752069550220611365349718106401478200447532530518633651950497060044431873776118153093201313990305846275319734461535624215547472038021042666267296471761383285313017791712333409254154995264917826011381762426305617063623226872249182949282961160133111353968995961641882284239740193633813785240517914183421793401148751016455926804081204230756650028461246373374586367367902443498442319457636921975344639871147234345800771388126490492828155902185731753386666186121039377083432413510558432836422668780630158726134782399491133076461070036893269639461879491545655193647127753266718768306057195247722313924951180736344588849779554904613086263662767263789736237161876158976169924333636011586603448310096340385858875855876077312134030305117583470701425581964556044176641131516473977081634146854516104128008455438813811572270819602492958184023930327552141788124073934215626466638870071275066442125575286968017081827674999295238661239800344658184819304129403046384155122658936105275823848011036773455909687599158497403199449868712427574743147092917101965338143968388400652592020853597946549537135490790448727316664397440510464277451042894633388281560471492953882242201365449427418016342382226590872756410025912486424824256971106854493531792006550380147937211973067855106019406127629265877633337175787491861795889368548546354112010910246906904153290185098397374343185254926456035417421941461588127075712416410849191656955403833487390121795036516475609076735447925676)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15505821482665338842387643117476476584276757957300338121122789127693124321961098187993616563768159484616756,169746464599756843490641785119911154626623588884836385923140,4646878104967265400450282054610588901446,5709426375458438751001251292861881176738373710,27585225986601521151303505958019335,38803181886794910097021160862064380637225300,562238000335197785867952956513049318245826108288131155272638095481565369070928303546630421985465838182776,37731153500126742992068947259803015276739033135132802339481698328221661329452819933885627993477982116446556234239]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10697238434971038995437032448782930019935242189066723287783190975465933002268117509873653098235028984981549256593411091949298989040729389503033544628759638607670558910489842362334684034656936895820128065365291874607378821443403599688253726125635175516577829263988094783946031154179566846711108262090435652641754412144013187135696882586772264520205617782136720565470553069961632579163592886674997242573517452416873610641367268147255037593848542687617701749300632094055448570122415132967464673933021572135045262482762842048746324877573647887197980399615769291729141526569969479760484998614108887194724914483080786875589071974283859963194429878694776364411975619096527919009585242769401069412604376676211376716219311514132888629375349730253665621316819777926486962576629859755378762111200657469426085435648920357380856587263087308213665371448516593662332235549355531737474658730647173924277385235543102444586410726914481351057174039986201373567913291423756757804360739491190275752747949254967659931729835199161170452595668973139242536412844081697948996565683909110043917626242891199606809198414987197645627487391740873970382006292757541384399475300872532734682993591850014587900619887168020467337256679836596675606108528703583427027619336534621746054806729437565559749164976062232481553617757429159853847622561694444852967685408984183427893599641873802304457173697104902355614935140184760160194165194545390537047476972795687366371520122083617847442162822072386772409718699824020258436282952363362709553726490213799689109667494261268132577078857380786570784052475516315190107854289469614594100574323473854930370116399315687371943859737152191213944960777678070990933327125677389595310220084549559934112257526908760622890758533922550591366826544373502998956273866134235196645703642346570831414214434249938938214200153646756043778357929724750478766925024596164094180653728122163241136104024940237299543321131299768426935959909994191996899564296175775677022220482111433515699377548397064498617656407921304962972927172612028032652779614690508961573495365542565777201517281226929532805419235887611842569775105180234824382355533322252408569617753656983007658668314601794635586861938361738061074096239514004851711430635843989593802436927660159179216960532324705237554465864178454758909747129754117444019028149430732634415117539217337497383142997850140589475259036253250430002293816122163232990634097178059627903624571806025458084271594067123923087497623537331698466078819387421997425544686277241698788209583220658732447723086339086642291033243420743068877213181972565688270521676821918749195476179003190485651438931898829870153649215901011246295924302706108222595891630274303447104860927484699770397992654295488425767611825755923526354734825609091804396861871939931212)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [69909253366503371418209307632130,960849641933432878876581883946120675727643201126769308,20721069747036185172961045594690267210692234363556438782,8533844848983537250785600256,8377999072301354793726696916118999094822604759003969055773484010909236149860858834462030665196359,8316000163838710117506720585,38803245692984348953718776250015560152556366,4736716538915394298952778425544968348497,570911811031784087796875900380324690,4736724327756878534389210805982197097302,22068054025910384210657657361933143,2967432401262328474184832146917868686910297,570911751599765191739505286534177628,21332292747296004459802478541356393391918161787506533218,578212200710091377490169878857917283,38803245692984348947671785824559403101496164,70581019603985004606720223257447,70581019604872646338391249363817,2836696832719398262796318354956207759172459,317868653774038357125391311604367210551178175342,2918428407213271075427886747050593991697263,25962752021863695186931921819018096,4736718648513749867438674265843366765426,29856964820279730161315023364268916,164259753417111612857012236798374419652290341398312613159798,281815159004980933183323050761953780599,169727697506921907195796180542500003090268138870944626221962,546977864433459540506284932137591692,7879799745257247265131701133,36961751691107740095474156452278147137774482,7880733741073656192465740691,65442650848543003074790019933079,291119349386708020956235820473979610009,317867902244478330172369819185740261422851466147,8615847119681118952646288292,4199311454657918706149969077160,300738741192617592150585074490192752002644157355,4480842665448804071271954917781076550572,2463651767849920656522968800560752655893057991975856,2528774404272719611123321455041563656768151611089847,300738741180654215669967172174115839210342687678,36961751691107740090634909543474431728395202,35536663516926800410136914683995075,11169735358344089784498317927185855170213503072472467623963143545807,36711272116779079061275289806244795222434779,66777468166502003115732924736477,8589250751613829999698682847,11171039188288327487476368190462292923599740928617397547627526071270,291119349327285688964126331931430331368,578199039156478248738738522048013289,578199039156478248756772711766795250,8615833542823565050775151604,36961719940942547579719245601103688176346102,308768962958702930644867940930277828465728267258,536331471165347834514038716812338171,64551335232726871148100455605246,36722161153980922198859221340251612038407167]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 40317892314018214439907639812849576533639442530363778081069025496610729354613533148995380537015198957507065463989007905455235043252383875393291356797997120598330812844945186310507114720727128504124747212887452958211213534422415524998606714963019232267202409687787584480364936849281180261583731953202656835120727401739337704190177790084773700514690258428507991548960862225563993282347304471517047730866938652571105647696027588404830304193770129675064660548347166112136310321914383012967576051632635696059347150408351957466164607558659003668144908010592975260177517331396999156675635645028500817233382454618140433533864093415953771670820740175995568716845918363048045840737118287840691806790145155060846237754947087519728498804306501049280869573356701765842707892822710316564256764397159431708884241122124235116029439873125605345516028576824531656065019988097018593460491503088770138946126662618628922421724953343361157979864944941343484302080453364396216237690054425320123669335206587859512848275392085964324740551482001529005594229227802300312759327226633394308348400339345801267104136121691148719128838837855580507485815750519129663308403315294721212950954617706217169674970367460386134067523362352850042290618839140508936603701509044304336459333506508634242872562607470216716144968099232625748013540998788468395551033384042807095204987389072226700202471249197338228432200449382442040434643945306015202625190444332930136553218096055570248871163924264322791722734086335107243064959507605899971883292703282480753026529348257166350601655089422374990781954577456972409494489333472694005917330267516719240023129922962722114420931900535098609393549826852057335890997146902125359983248386431129544241264932814629663727104769540207262878597768272596362307446546045535237938905147972790086442412008974590646410459587775359645458372395199080962110437182028249216648433757707283691624016290621784176015873365249059531557804367166079419543709334308013982173338212665838212310294112341361321682557396535788969493219664668475774359121399229426652967899335448455307675900880403533273447723006310788716786532599252604601848700928189864252164587789178317846464545194351772176752877128950987189877810159960830821867201268638536199497027880613659371278208431196748522823506369192203684129721077907892106170576072497158870287399762209928525566422508887182656626825168563883558772202065549186139463082134080250568376716720455812549373773692057167891784728215587222709067607852460430397732059134176663987221776019533955907743998290732499208062309836980661312061703910191665719597946668894211955481557804340915043130109325278176357236806274123941329348763756937847659020805809376075673975167738135687229458439345352919972271827093905902400214528817685965556401110943560677274795523230045214459403673416519700172872254182144100721391219002500256003108290135398497945346545942357007812856107063869209642670353120153403499591279455253456207872946755249725742353451764814189480552426286946426602485953696207377423186)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [123125231877737227287,2521395088601176248318687021396449200154801662075949,8451637450077722649916712001,1372732979489839657834930415566151677682137155476089624688960579,69907498015659915682935819314250,69235817621356081910089396626510,70580937397474190655024633324628,70580937397621764607614309737562,28558593474646053281832041209373793,29856974723800339592255804840256611,7879800040531506121725289572,13364714111732348604591701054101844184423554263557134722149,3644650234838314113696827483239,7879800040531506121725289579,22068044119972070678404813124150385,126446511218,4691530820547008479691743811994499327091,4736712157835671195200899325692905661556,300739714525800978816940751025774007076557792384,20718713074575373658040483162416586802081787615861908625,11727255884768890957004698615693601614076505569718750786526310933672,20721134342616632616297048859440834884527705322764215476,578199712603116866558250497722918076,26937060408415727870973357081535677,1892527067617573368857392875828383971904694099567417313413993284642921485919122808856820790898678932984,11169735358344089784498362528676918792648252894028038971583826601466,4391782523769368449924198087377937343997,4736615763842208414824918780702105839103]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 24426656165274690067023549116586975766749613683266222389673489249033451306918640038786688530704762851560663108682559210630164102311039027797815950500259795713173158253996258888092585192996571959028241947888780586702116862475613778882470954720578624956531405298828756718032677168794952638342038282868219350801189642387348753359804974678603620723985652162805778450608191356602027212982654815396661569020924106401868502958044548442803096684871397458002959885435500084116925114349486224621283388079129109238882809892066208087365610579756927071495908923938467848259270258841502417927011074116639417726207735617847316836453254358713396677397503385723078564436485048923801733543626241926385451412189998468915352174823805856559263324669178335203953669306236176093063522212569181169066678408635437525036851062579027821573550081983354581016335551569625336299129822904894646151407154367124444362627453521494348241648309133490221310843948226197529804430554970368001057338248028876978016758454040246903044844651569687957343311075305737355563553195942152742883650726273843319085723709842447862467363418052277075189837877585347113166904388002651117207441683684368124365715551920802256403096585343956668773185648433770296816849367035769711100172979063114446310316773716415820183381080933858769660049880812892003616979856143568522821139559731046413854760180235854160995477237121304003853235587471460566964881650690852318702879508568980048323544159537118859321696979234301699065481172933107290984561088766758989898071455688987069183616773433826359719898781117763116319854667684109455730091152257541584865236906739917870836516365042590582566831992159487856050216015599742474981161556292016144405533847866825407953736737518482637366548754865450712222757828119150768486802059738286678625368044558361984357868879392685908753400667667292628536625717992314653252077294179244776741030761657572446512968384326504138912970712441574375497976931560576782996135191427159401612590539587326259510074931948161482277266523568470685786586532495255277071735259480528953096011610624947003983193372300692997856449949069849266704669265607069089744098079143281055803091906822527590896228544048965168838981925354346760434519869183265049322409493528713561449774467626821863613445165150406960998310730703295398592072563679292586641569429830223307939694862518772770556658154186647587059873819323324007089990177214261961131075923703057273311170063135517210973062532682899676334840884961181080653613436296957072588157360181316581932337944239854238823143285477498619002810143986761938908865948939939768531532821890737476868763945999497802799586427233182646518978379972400340814344656839227654809212851040373003533521519833925384708763138528628259714597557120558609322938315990368407416430149560391570319550213850257458576011813524836801668835561240658778776148512278470200259491681338105040718048991322818233268529257423140201885603551202236193720)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [70581019603987148333339675502081,4736724327786591513478630894235364533763,11098601434261965188537629470087141146839756366878719500677101495870,67232975694721861198062869915200,234826097466519932616019592346455220183417738895171163102649457332444723085006810083891315176744517,559878120757253355600389289494292050,4601143073355558255924246935057416070787,2047259024834646861438723360948134545630875,29856964829951874786206165306418845,281815159173344406041517426980057294496,29856974723800339790471362243765922,27585275504202649700521749582063268,34401264523347696187571032771798704,1631358829650352800327723979126577397204865651989128885,528966688551307135570590763212449468,218001829662727834747757170540064909129,69917103882853906500916520691552,1929710330000007089903281450190746814222015936015309656972219135911412827265498258644677690661347108705,15608428149029404757126024457524529367265849541291463826878501171752111305516008485005284028497937456801634,1782891125037824895358952667821660754307139036319200196312264649436206848070508519256684457257372591971,671103600564824497455495821568412201967568231802476061043468484026568865845496222825227094254956280261154499918407524,689573290969384409586251621615354520938699359585506739169069246559809047925885540299327531561933584467782606788863845,674797538645736479881646981577800665761794457359082196668588636533216902261574086320047181716351741102480121292498790,679722789420285789783181861590318617487429424767890377502082173208747617483011237646473964998212355557580949791287143,19787841759713334762035962303061971589562368502645499752,679722338041304890693781289923506137506934629379132427603768484763727031800694286161022645571880664668470165333190506,237829829235783712419387591399819386611849908529020910097285942876898533972219390545546536135272299,1923695390498705663205919124721099572713657207436141462886678014362887932427207643761511171900104091500,126620033829854377208401626082422301918962210240118500478787139485388975394736514806679795282312581684199008109,15456547098337508635670341894435501327384036971642331820510508448279310911317630224222121329370975382382449,14600964606825505934359425370235717372577110458109772765861832670121533304078469529655078698061586977892210,1037271317154324760770826358762220477845254424790145565196248118680051460712405743846461100299666180024747222476662,1782891125037824895358952667821881623673505096326201423941849688516047309358915560191925379529250547575,129111906643947716389989826604205483697994220572494653861877852028499268625318271452750972420507775134848886648,570911811031785120832593610996787069,4736712157835671195938823138435496552319,34401264547526950503678560564979584,4199373111055454801342875608962,231021370558785811531753459711403939246553787864009078233424660551366012930362609804042097850951556,232489861645981437213400037134395506325343147223129277012763251656743788991836800182182884285720453,3644646609242095474844290688902,20185907669662948196797485226015639708694389285583955850,126620036075887465219956995922435526390369649788803881803246299619508656140945861574242828629275190049997170584,35992595757355279197165471778961212500453274,1782891125037824895358952667821550299369441012458440095512373067590491483840665408731213185415152510876,40323965894318813717805345674012573,1038482426398829167847326,536106215588545913548920349832357792,4481356459508333922265401890693359708065,362235157135993127840170233060392806306,346276468837817170751503705438990215075,291121621600943313329644225852143151012,2693853041988778158984962549669,29856974733472189069246165207656358,29856964820279730161315023095768999,35536663515717579442617106156464040,40891873363220322565869724802787241,362233209648263652449639572424784390058,2604039642003906794409482243817919061152598126372779,1393962083348150193603015755314243567003564,1377628529735974857917716623284116271835053,1850149084824902512397716825003601823687341538255675346970102775417995022120968867480797599343738726320,37567315552668173900282263001578788907755441,126764632968600561586,69017936546041208619382311561139,536331461253361498745646073495267252,4199373110760162767775937898422,960859507292541320435064824582874571039708229999110072,14600964606825505934359425370235717372577110458109772765861833829776619175125071613132480212643700583540666,71212020332159579052349119075205914643330541768036546863268102654174379163032248650707591123031993582846000432678407612348,8533844848983805534306936766,8497326630073184473450847814701450453021074161522880429115307463751862576271264791533121311880400963044475470306453441,1948301961099540172139623148747320415124274450669739286017071980591939026032574374141930769739359037378,570896698239230686653231712162654150,15810042085681387849402418048750771962157337970776998339170467063855658048446407354459986431578373915518923,1948301961132144187591764913913488356189786581923148478998611183634770161486204848173890330244486899664,40891873363220322565889516012087249,1948301961099540172139623148747320415124274450669739286017071969700244179405114585556948484805139474399,1948301961099540172139623148747320415124274450767830985676799620400998761031560312324049808927838283748,65450342038150913602208131033062,40242836246231619959664590447880168,130748331344378506447191583072908163360732103687438066773848970987483118103630538689044550024691383845976647663,308777484752366908594428822798686477779825960944,4605882821716234780213093648517099844356456737658535683996486966867577087436588985960476058504464641424467955,35988370805602501830605316021668694835963894,69691375926674459633988532283386,64551337650578510377358805018620,294851338999736332811514582793010868241089800191]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21058293682435035735607618210699899996507118684082517453648978678713856867075403604891069234006300136695360091451198491925149009147772671090631219564806125790242614731778783337716846598002834246047536342403711191729462834142241138474693900278304090299636510412304359916280425245205371262722244855168433874961854199800498143617333872548684467107016242002328685086593707999555977172404014155556331826449439400215834028526493815594426117660370548981734475307028097256655320736870565898464870369834803954252263651427927226878675482337930594529919919061695109596975512604788627491643192613778766196481229848892028741634881171035524011345646432006049006280464532372579735825405812412653718303414733674318559716586823918130397394798933446661437148805257739094391981944026821197577201131211321858233400746525315535800268571073824487069044783413066766465516885572695059234619726752345208808324004266838742919042382384267372336892806919405087169437033859961106490633724927333381076636319292346642389682528166882658282845328017142378880706101505734930306250686069031092411009141651350172770322689525975768692928116579861709535579744288242679336530747872855239609385330050394631188518627636579008738602027944909672601546660995269026837345040856084553504677736532082149319585512134065749856932649955982092812330077464039053393596487567339390790711344491593714293305912062611225069149247203972087078010325318878914008404258418432655976574269396071484855641028315250517538066692679058756287853797354233742887612552499486059612319132979344552352489609032765050062777970589271936531827336133686119776302880572522594721832007873518894114368461077317238487133744270844470369806033641965291936446452179257432394715775293885465683897634054959597956945374578495674224467663621758987900838210763261429802478035788738457625222638900738054864177039480199547062290388805770205980386407007588312995866070095173045494052225731677907266339547522390797916811734598900722114888496133039587099702128230428017130865231813945530340999203260471457208158140031563601063873565896931119757738121782633433883319972738913718005477756848594314212641844084467507190403388510127200358472317285723481486880190689924436850010349530289919886479850197914761786762031065781846509932588945410627413768529524441096954851904395150281080527989963286641847320793334007424680517946770863794061211829695217176911185109016408451240201729665644891437769575220623497734805955393681681009061245280677599900984004994026750182821088291009669018944218132101507065500494960856314277605798237795029127402068868738297166929876032856711239417005840760374401358129845087707879348013045328939812552460236339186184727973634694144096914367400526534046450550594193473321099637354804855967815532447710145369452056007653028321570604801127895087950630667256173209045582362141944422874553094385046935870988600586099173297465741074767383210798220842136721551585019762499757911846442959678262912484021282711745173045328298497244393653291878634794171420436878784879732243852388408886381259225623695586349215362160181693335075549352980231708452207002355374007849231548558941797324961235086469450947611939008548364840045115825386395132431172590403237415290895582799411937434889825692061700247057916714537469389622291283305655058640108987406651261)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [35988370805602501830605316021668694835963904,15608849741239483910875540836917161933036129595805888113413915755493799870659662441992925645351567744935945,130748338064433285725916335312271246802281476745025285347492029407937123102569135209666923278130229382656141323,129097012336764125953041101688427911777634812833051814471845481608730278288041187773721550029109282283712522254,1013788166508569917033380704015537228025537525383105858146705260334092092938294796163966402527637408537884565284885,15106620885559468225141768599696758270838217313330359891171360479584655714174845022875308045563804818450456,8497326630219997509759586287823821197865552111309536469297171090876204587175275920828166495491639323283101874493958171,64571149525287041417598193477667,121280769051555316674725090244750916009051588206342933829651593568394609564937711004052555846057372695157385254,1868684779922844101252635980531744825908163986703375650376520749694859771140598870034658086708490381352,562238274509276884304068157711443914713669024669798595439826202779601539354687239233506731514404121192491,4393111670605774149243758927934247774254,2464390502335373828571912067832142566528269647194163,69691375927707477293315879184440,1041729053478947349440572,562242376038270441338719223556126154993549791410342876458803817850843686533293803909122775064998093891648,38803181887768465757996441042413848698726465,1948523903600280495897717326398235298243294620343571588547798453447189433383926944448467928246701369410,35498362203394505451645706585671524855949389,8663553843842675291266608508730275666302360354439909998902513638757133025389857829464849151752377539883860109180381262,8663553843714237127385216650125350260376009018436479400601261274761851538990944007909904266599738961336880177258539087,10293784026563776084854245540022960637837510576343715080535088322490267580797167349832479586493140321370744935,536169201977744753697307217272875116,543308610158230141686536649725552749,24309140885626566414948165253199162035877816433,15205230897235585534740178490103223824181987626692966769642114714785166754622623218165944717205866375391347,562241555385282568928406318054960936676682460801769286146581867668932997263472813620458391822590715996276,81921771140850048461767151332755797605934740998853505533817305162093926996546497807651895503878920452234996197493,124161403313238846570719627704375152538965369710994746275328571006194387695685427649455987765718391313188104310,83124224943230251074446565398311938163951090463894565307619438139518418017405177330705309391051922028187346905207,15606609996096808537429812754187526918851216928016686909315243892673498662321418618093246046554610739554424,83274531668527776401031492156506455733703134147024697779344704761696479395012512271086986126948547225181390743673,683416276397503911412454187259851574105721990573266356999038022454837566099423645387005860279507901868313732834240634,671103149461130636658616987228556694791634572051245904915304180766010778045830767070938902074856365730561661587269755,15308265717127938877461593952516053613839679379074053327884823490741320410555908219781234752435891371878524,562238001002730401240811392837861830982877581086160292969643817375431995104976207515601346900711400646781,15606609996063421517777690527233587094018187219957053339348807718043884966686701007562640121420173059139710,15156421302885601378577671055813977344852385566379265080948928232827242694542297294307548266704019761768575,81320544239659947155427444299977727326926566266332975646916238673381681486117158046125188560292419664258820843648,4605855944779996236218926347972148549334376650094990118371975699855999622593852387730745613167357922952456321,10147000115140411508111153002723627073626530417036945088615882636769504516727504322115998399094092277431249026,562242375604385852451426356153119760253729061862481520213144501099488558016560738063362775601611039418500,2967432401262328458466435182585465026750605,29856964829951874786206165037918354,40242836246231324685605836648917142,14804781378363771684470078859762256910652835746025272866793059664696998005626169141366313220014454954109141,4716829351411775851862470124747000695437593072487647293010062808809799849480743382476614546622355261789755830557299608652194359511,329669314667782341296265603702249007400,40242836246231619887554211526125866,1948301961099540172139623148747320415124274450669739286017071969700244341793143223928045543068184717770,40891863462119040783928672781085132,34482631933302098026363316688169422,126620033835596110703456745015027640715431993061601366836411187781805198380197392075974262370410799260091132376,15456547098370895655322464121389441152217066679701965390476944622908924606952347834752727254505413062797794,126620040555651157005016857700727490308847659764522379055036174838584461787011342337074264722761151592999791083,244591987909753952336805178617969945069,1037271427273620770392040943930448794451566370379791812857932160186965978163283652930724693766145235304306056473071,921533980321584991876333529539630985270721203238913887123337751027,4333296167406553421493370907635430304245,65442658105641443019173698578936,1886785534469103473550105483568047015651497397424556321712813277820584267092761062136542308254145948153,1886785534530214552840140066156100386303778742256100373522791365339668480573392501129442409439647869435,68258597399138780888989070541141707613501128627253761579375526335339987766157664390366512855471577734547507853335518620157,1037271317178963867546880438882089052670487047615519635121216763396077009901361637997774066028881216673553110379007]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5512722612767552392670794961479030891083258304115698267804740034580053149686002794613204822045604451976044312427617487532798826946159947511132620529336514257977106807757943602684917830498253281568562142435411101119010758239111341512870631510616645599987661976256451006280558225218314998732358229547654700883526459965630760447736754578107549728454843761693688247432682285207378157504663644968347161220874829778121655871375991015333551285638720624982282135492024770012286885872653020494423624407864756245612365639326262858990582230351657571700575738477753943518458396687111535028315135901958871772027680823048211613851952079751376634520047104835015206929322710062376015598089840445639544776238364625517289666340099152099506583973368725150372498000202306910080694496412606372903423264622945112991872839118093617369233496081354387455720104463003148869675764396013573094467967480704578216556273148961328620540096985824307363407931458530400720919509114704492358429656625809666712472080835212556949731998460430993130920486913494544379577010113565450403042086448472021648362211884329607976430681400822581681174833660165248351893212216313794912883879117720032289205188134233277122608336627573498040873886281375982374925916260060467865916434321724079031116043855004454421023204876198427408324553856293600416922515463534789321730621559842589296477551443325743280360140892378725898449055994262011006686778172869694656508163345751175956061539281559953136919628155511230298916440750020289747397576061359456502594390039926503597178751712562806283396360757537560286245642612219608527278205061970104154310458921643539420604836067999618131550132226266031759735446195636011873719031216379396002727427091641440066945230007250825685185692732513646455833858560991064673885521829379928018258114042001472307805652802280325758699925233046505222431850071392618931059144392161037821597222175567104002469043067597170287852883961277971575900128118172483036227759658744281761422118778562419919667021022037974628214439911434399116426161658314299627060599242161058092531439898281280294067474647033028451406368337050440372824497212148978309686144335651461049051287950797357370713768681124964990097067668065285462450953590333811364779848204052626970521812849657451861657352093030568503057434963983419508043508459835048103078479048915707114270777419828971548468710214729248150796246774467160896623430889126857906216590894877620605871819636962937851695413917615109188895340846159590185691343552499468539547825202024190094316310405126203478590052495184783765293003539050948091463929032089841451428557975832283243101126910241266393330759543166558292318608999027420224309463028757741419013851578629679348681559262558577069614619517558406546424223997232030272359686496924044493077340719669924578347988933038651511795387851476807301277849245665706585797364634104951911460664908332486780883804087757828712474277489039929863608467960819711325321157558663485651220351966325784743758040635707335472963290609379486130859101675736051895175902540333616128690731976038592282169350167242347022769166162620126887295305151451116)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15456547099038391604047748522137885435395051715515727401479980195047916109231615995365964596194872198801923,8497364808293375141160348078046362086838481479854980719384185882172416020496887263246114747012368843610249016008354325,126634628012882753614398227286141372559984426593109763687879761239622808981796906525467006442035118793216338459,10147000115140411508111153002723628882877924750102498581912523397518064724071014722749811515618842401073900061,184169367571315322725134444112179844047429137705504,40891873370475058345429379814435362,129097012338678270710403163500234188026290161621001953729200498894898601371375996647669941864507203292651170340,536106255201414701339215709775964711,4333295112612308054594315580825606924840,40891873363220765341764092290705962,15960490486381016323964396400423736181919125579226719369843851217191152376181602361131172844933360642009643,69691372300930018442830211558105,4605900739674172202646777986594072653854608913958707743817400160949454619922301205950227274558287510352538330,8589247504806682855256206043,15911215555206950848976192511768324656033114176173482708520035981464105697891928657002329729751195836328668,4624255453578620174756370830444948931905378751311736915012747536504157799559456037846273746585930676972923613,69691377136633296910143003405022,69691375925493147428529279970015,38313243082525698025324901408893797280099040,38182532481019269271879548877633546048073809371290728850993710340552059396156026937995393160406963025657525807841,562238000335165193292331604735669022939568613891960530708227040684216991335105653391170635409546402704098,562238000335165193292331604735669022939563677579646233168903608487511409258612121465755743943131572316899,4660953672000123483001239374052478963128784288794349786078710474296966948169555855867806210063207351565003492,38313239094111395236626066630860337257163493,568964071289077573608549728277890498428806675878216475735832313777396692978368235126680816678236403641062,123753841448557456669580524088519657689547488774932177516085823244999916240877185588478040004740055048556489447,38313243082525767351178093281168873294506728,68633102490759809518243747940401283079880145657819553882079122328184689568144967541655380364911291113,68632568400285735459158034130312515153187309002059492688222878641703322054417318817694218198498519926,570911791224741243513593725497486200,1057562725047092412218991635383434287267760710123489923785662283262407746907461266465146460016974354740039794142075,562240188353579576561528410625540193369017740791899814028646765290357525797999583758288618568820830874494,1785870989814090243561679597899646721174399,38182532481019269271879548877633546048073809371295667373583440542307074781915807323995636018285242784515350440832,37731447119466179081221940833342831096898992928414546488286293330656614589180586742612357492312194895234648353673,1807224289351046348201913923310822336345460809412032581638192404815715064920221214010622202772738648970,3712293295764972339945897830301363178904938960193528133360951492481152191539193140013953589055953884948219147795904441238,8304966452973803184438999253342231570667794675448605647848680019433605206610216683334320724593418843829160498912406457,37731447119471921382027435817585823729359492767394163593153018729883734798254270252062851534813140405461926915006,309096014802666939033370139306744472345796550952982010665480063240247679797935920854639402610694954774093747282095044,309096014802666939033370139306744472412500031580109354586960292434403407464097623259099003888974605284624488642751454,309096014802666939033370167828232202026916884059762930101198735568415158100377347104429992799696753701498460437588980,3495492418908162202920635714886547065136911846390882859976703479710460800142434005590010071193140448960903994722562941714999621333308705560771579988485441374021977168749725598460927]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 729505641901944431864529296493222679174794148790874761812946292615667720286349174796971277471140899940358179291800095597034205999432154982187232082686101124253232681443078274655390111818049406274752206513113421709108927691919819102904262903377047070709118756139437199961850215508594459653177442632634304503745550077038384013569148311436497783940630972130886309819567589757133488417065043688009351074590665252910591031136112983688710421478439474371502115346013132172636673023239047011720889185960108884690354004681653299333846111839824251522089072535669472147934067949044885947054623508142794406214635414343105029914875321367151768454623324988386381839084216745502610314741495676835336671538543162138364367255969970874087387935176941885799737904510630904591347765375233893194182473059742305214944747091133138013451704070631909537153607144329841719678745834845714592556423632096397362935748786581765447530289965380326954635771465254750926443748526462835917632324122693247343869290658008559324075557822207349597046342462712877166132800617697189662738873730308559916785139155060111904976105708091151697010935532153346714139940561160467034152308412967261651602279558818231132168266358599886324201481575406937536883666660032320072588619026458406779385026638000157043527926244114208150750935632584843973996630197152619317109366253427076313411007289447558411664419204998316781416960477985860456176721136595162368381865758014302013469178689111464633196944508445124969718587214966354552751420323414874140130616097911944056132960406644674811305349753869652204924972138044570947093616136151927848904518266350982269788155522215120418131921817218797142006930341832033972897576162498157809705582598242573378455912122723125076186893342616542284866666680014105488491795039455416551971579122629653039545877820475684414851194095448303896933960414006933103715548834052748578138441882767808792067390353618472170674421901618864533915881322419176800894643067624494940596693341088896966855548786426530706523382287034864462186086735817908482714781802375534492826609621945155085381011853736116816504856923870560984510341540921738219448890085038222441799602171781263423332986266653763363761170636450808592362439063441918084965277840802641005614150709141535606016418509826493418870001186592451426878896885264302850126522632991438076157345581463719426388077215788289079845729446720805759379287124156369458682684437644343171885302949063282048925209281820832755941375231624266004035387662678845620794182473613523963040453492574034240356868994638340486449167645959057102238498263856519017391902041295796185001302794738367693388604240943680173703529366206247379324507621533011114838326629495863266619411095862505636177543681599914850966293465909894448526570295618250016844801479764838676043986669884400081203623409242373825862761437407079169446607722931184552617627413647943551730404896872397632794492323212931195846125522256504)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [68633102490759809518243747940401283094691294102165225373144574482089759225057201723867636395365477730,68632835492380319404483448562688011885865820319754259300482878947983711790679244961586627494650424676,1886785534469103473550105483568047015651497397424556321712813277820584267092761062136542308254145949029,14800301888879330509099037733203594704752376860375035512828467494754710642616970738769785781827307407781222,237829829235783712419387591399819386611849908529020908937630855676299338306288401557240289503063399,9112342405065012502933157768882814090407188346049949055645291013710716731683250161812802287807848,10714332682005695064729424048509978176359216737817438633105572219577381526018730574330023853010281,11114830251240865705178490618416769197847223835759311027470642521044047724602600677459329244310890,12316322958946377626525690328137142262311245129584928210565853425444046320354210986847245418212715,12583321338436491386825068041408336276636583194879509806809233626421823786076791055600115679079788,10000216203717046955816471435121834730896084249376730052966507198634215516782686299595741932568454941716360559,1013673161260209547961728128364509630957572722992810975235517023414691139143573523877902014267837112135254431346046,40891843652658051479112226904386944,35537247881445889757286355971550593,121280769051555316674725090244728681212384216280018983419070607138550005114519049910534319816414650984852204932,10000216203717046931368060404686246043044338389652368322646268730123599966782752741704266265837181487370317191,1047463896449655229327294545521338085214713159905221663401656136788793653973798848302461081100505961513688810761612,8304952660038204760337454727295280911254566635388955758230870365589178444892790405281091395983163895325922663573073293,4722653366777495269352516043917138963857,4605853698745472982067619056220422700239442908956546670487647254732434984461092375877504298021735523372084626,15456547919391010376588971887295836219341755342348923224491353669474299205166066148420475408947249040960917,1886785534497621977218788288775805255289228691679276879224136385329490233383722400333229022140713512342,37731153500122914669097935308557702764885749318090970512705156312121419073039272428507122805779313523592431512985,993647065318701523270980144078394084822928229807143542578773440062584626938132639438055068938487381404121846361500,1905103759289161198416725189720157094586330191408286975867879106649267623461055835493539231111714024873,1855890617977457918334884929651600912452914190658846732069148624625023581473312975567949594040589200814,4605900739674839792303137496817759918220060415932990866481820148925663042722606475436938199531981965474508213,127867697080233852197892430536025390555432094975183855832250698039192976859011388111886891782100747762834451899,1047492174452152746443336645476649164032835182050107549936646408645575159795002882653674736941165179972183356714430,4605882821716234780213093527055828107294302822826761298366482215831499140975953001553809478145274440193256897,1867920496963764483918933691900747829962356622528759400469490362960278322968909543145678916514215996866,562238000335165193292331604735669023060891664903253052184620771583826781079281934853467723331554812997080,2532115784877176727909545072619395836533891926744858099944638207677440670723365108006429830238965134502517362168021757424,64551371500501459586975696793075,730044837499880361772807061555008204121913261150145014316741297432126664180,362234994728088530918591469038516710902,37731153500124555374188793905107768409463727625895064718789475363462319289958864925100836903740210266646564154876,4991675296497185677257281940989,3712293293359404117988009164354000212187762404954450351308827693697682127370675034149296039411038663882220750014846709247]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 25262157078476918332490321815097968775705527000483835711397586046997413236333592310732552466651921665538468590041876672485800095939888953320347356384424686001189746610558908455697984844084153479280129899550961749551929141728918986689565641843361279167680995679678184565253221489429672625114465665078877876661286748575899810348781929356590180874227807765166359976461904165329598934422231282387796477629962604154426264586418237362578188459450625806938060257459833939383801330073127305528972409587949277348675051621379632430982662485194024402863595902673718419343840249307939211656919475711962916637442942289832085079527101070107340996728219659060580924247254297698265271814932782834088772768502028780416348962735008036297362607003051906091424587644436115974685009589794241303098035060139238282628156509882270803428019025616671613596759052151011497112049111070564181406155285511815400133396243897465840069217577092597021286740253838248429021240220439846394624357541133119794511069306297657552068662303820078050692935246554282953260628610240839459266509228710284113762640950449559754762165401446839032247750421644399643103671930185985468521826872546207830107983174003501730287486375747365026183026166425270070067843818923246545418147089504331607180065547995837935400754874551016158023978235784402451942881615404693483440794081317445254692027326216568112795130885867608740966686182817474326581380922370775522926480976168731118164037060928446917484306633222460979529313475184987515303741861732526041023736227422426345535010763056182406820135467973238083611781955820151101492264205704498643011322258963417028260626015838778528746508424460564753311974343486409967279812599900337418103273964913314489358854299002859348214883066823553254423182033485557516219840582845121845747980225633404763474713139476616565538079343126642020706907437613354508729699071422022278314245003820295126933501305045938118094017861716126743994978639666688716000925820263601139429152864607098677700239011816031893171361635608167810998695306610355166320475954290668758747824451620939368080569443387443588854421964151599974349212620314407812970526436875690047806973066273517495259437596728576842854081953290831656658483384420122769842805615802192768344566325838282437317482335225642311568344443180070357052155110135327406605293025879437890270546268723384713268701541636445921849378563981260439187819895538490666019420033663116693643489655581454458044844323861180566544731307216173977939191185372948507603532648498748649585980578560093787597339945577634498962928825379375976690700059546632179195654787985241818945664284287261597538967901211357319874527227375713152059331031290204635362151712281236902918287633435982720269336701645734176325214264279535674705971591568257640518131582546142109911899065380300562955179481118170144434577742877079618293016486633570284598772949493699292714879053900993081448196193129448968264165370234058098984416037946386452859869)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309093609473006916969250286047704701042533363819054663456752254881865485970793539954856718289261123200252006631583380,674797238013915497635198722498514800285969113061431785081240801334652103427063152185200000386567571324997500556914390,81921771172215498897081235355929163104990159215752061801241058076244618649834614892515289992372468137511209774810,129097012334850147975951127366141880769990321059995725911787600601527495503889844913473096436167325436101111515,1886785534469103473550105483568047015651497397424556321712813277820584267092761062136542308254145949404,121280769051555316674725090244728681212384216280018983419148430273994633502475932112119635301493444991885881053,37731153500122914669097935308557702760360411976805383502861624693485752557623187367753269272746976366144130232030,309093609473006916969250286047704701049944057530269866492747143239157288621516343382427538618911443517937319900458719,309093609473006916969250286047704701049944057530242899963860797922421512073402818973457714387786408576758446928539361,309093609473006916969250286047704701049944057530269866492546177847040347708366568833533371463152411683559003933224674,68632568400285735459143207314914803218718132621543515211482786837948019082967551194987935529433149156,68632568400285735459143207314914803210488601162382172955010443816208584787967577002162542745185529573,129115360329519701824991729027442228078343047694644570390616588035079007379881896321915933301414776952844300006,37731153500122914669097935308557702764885749318082743994352913641782552728807835244648834020276796240163707662055,15913070617227907440964550940219698788653619143944145693898675473981526986232436749536931993643172382224104,8304979414635307719845453345068494478479598013640545405061742612719116587750553610878933269777426447797731033551580906,121294910806419947218908254011289496580923149773322699768826525594743894955151232874560699496513062933310320363,125390718571409524900943027704257071139232449878117001037371822440809470850350121819756527987193407285850386156,126198030084238096838921196998519369276968724060082842615855526699252674549227013816925904635436582878448824045,83274531668527776401031491658818954078903702966557014976558241774967273541615343875532550653375120418533210697454,83424838409510625056552093456009976824238329863708680433264629669198037109035762244752264849094739892302937960176,81921771156535371790702825874064801126717893032407355716011963447417423332962412840935497490128487922362499575538,81921826240823302645020920347687047469915937865636277518742268431331187266836669505769785841163070731010286137076,123753841448556755705119268708318929952990335742207726576510897429106210873605802603009727893399579596666547959,4605853698746107135817451940855087125698890209160727677885445418905349323441053080617471732423899212215856888,15306484200611514260685019688612063111607868742750066307719884294906884028171298787879269852740078648012537,14804781378363686117520152617764731593308620151369504811907767367430985534970206554236639355570948401114874,129115362570084663024589569056524196981956433828297707102666395934074880267539699825316800742574788379752378107,10147000115140411508111152941985579607255318548959138314565474415844363030852415769420747453236229531309813500,15761152383273608515428180471567457300066562778688700163300562819079069050199867431041066588523267167989501,1057713141914082027556866200032978811435617193664139286991581870256658714207622103857468688764757603869030264975102,562238000335140744881301154323782067900306164872849187793267844101518307550386847284169266115567910235903,68632568400285735459143207314914803218718132621543515211482786837947937953329136588306239740428005121,4605853698745472982067619056220422700239375509089878867424000209582095889621109483702500671934303466252513027,4605853698745472982067619056220422700239375509089878499616089108653528968282944459106059497769272990498926340,129115360323777400958387654423080610202145282292894876524977589028348878839778199243829375879040203699548958469,4605853698745472982067619056220422700239308102637175342869255936172981505213795891794889678532493728049901318,4605853698745472982067619056220422700460433621409075275839661808566739612447675277453825830919013168748539655,1013789010516060601379676602458548932571588117126112955089882570636868895350874804902887699250036553009533114494729,37731153500122914669097935308557702760361516310172033337741745950484819461253936084736446743799657516927182548746,309093609473006916969250286047704701049944057530269858264219873170043868027545140004061956826109263346350331353214731,4605853698745472982067619056220422700791744409290689832241798697712939872038565707212425799676680486013480716,1057713141914084215274846295296507602406100383292847802742998583608187597149146410083375870680395001046554978135821,309093609473006916969250286047704701012872495135101723992735814006665081880666613220934148345461297335328230495858446,993532060070341154199347939284817356491851499765915512169026413678270712629949563280874150212878459697889850535696,993532060070341154199347939284817356491851499765915512169026413678270712629949563280874150212878459697889850535697,121280769051555316674725090244728681212384216280018983419070607138460780350335640048931205421759212679648620306,8497326630183288091520679978578980982177296330849316010266859532795565076388882242253751778100696441213852194602856212,123753438294503163700361368368708427633020368220642707811179568256686299558199288295972687823660449508767149845,309093609473006916969250286047704701042533364702545602294831490949942013412996851723497817036414841379259846660042518,10147000115140411508111152942000400994677695021973355400646586468049581588889617761617798023989242411903725336,37731153500122914669097935308557702760360411976805383502861624693485707956132790631055258883603466139347970010905,127864245172077054361242009647733904664181031175244838067002560756377266222148351409455595650372185198969335578,1013788166508569917033360329676459461404498750718501035722140385773570631636847753826071753525717331524761673641755,15004118660417510692757573973301918717957533557992876419175092988834984386688690505673764009792932214320924,1047492174452152746443336645476649164032835182090545822424142491807795683028897155887172217686356662885484379352862,126620033833408859978673731876427791679041407813396530309900928963557158719364409524336301844310556060151820063,2967419107278430314271948121839390065536800,8497364658078394269951826689292198677288777598403979840113216472689005443394198380857321971692167503402649537105473314,204621648563713196595010806372658126017259879116584,1037271317131921024235561625919421969289696211556784061441863647430303023866421034948580224530072305651927249694508,1037271427273620770859296256182053212919822442387134975439917980326058435334201549203632676305859408968653746581294,570247692325059282125044433536648890481571863032070177470502689210101337101974224669705594903991346700036086134644035077386038,126620033835596377726292105461364406867298286706935160751121311076586656926671266034518516629093157610178326327,124157300107433696644392244130971407231474056475497587405129641865797424486112712075066857641527553816073973561,309093609473006916969250286047704701042533364702612995579280172923379616191246961153325068461017692183742370436722490,979859689214682744418645647823002007969981916228951551984928173461426371150525998997590417540059472320156584226631,1886785534465017961766646523609637314223716560425873684976201427782431660898383270836540686304618327880,121294810017906549217718778926386871000930688219168658510877044429264525623778377021793915852196981878787518286,15760730791497495443443930532603183578178121435103419995251700430617649152756259429291183698040406740676431,570245937188548575606725667053436185098230641490798117352005460734385139165757310188948814177886517266245454720353401808465747,309093609473006916969250286047704701049944057530188978424218004411872751460514607641649660508743697331865786582675284,13364785950749874492047203013352335110977574361691255058262,8581055893112035298863813799744709951756985811685751377298575292889473927519655844690703008120544649257410307289100119,1806677476669840150036503629541454431732467878463749452249568785980799638991327017295420547557570490200,1830737234642453281204601154039748266751352742203574789050252262651309121982520152450879192504824082265,8304010537043636616902476799042067319135637210118667274585177518535802319817918140191765234687980304189055093277044570,14605444096309861542780540254794140052555793702115621003292168442970860749824276925854243414984391678603121,570247692325059282125044433536548766089263070371957910828025991454729335327488756571114327328624680150390118608861708729560946,287712713940639421463530795924735281996404968143699467376426876160574174607639968823299289608435465227796867789008615008559542191,1037271317131921024235561625919421969289696211556784061642779975748712888906805172029496586641064902248379216670713,22481536029108124047941974923106342922111070206,15004118660417510692757573973301918717957533557992876419175092988834984386688690505673764009792932214321151]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 352704162884927652831380260793340177810446561552491344093545201230802130977496783937724569159178942307496404579192870566842914930775012241732270126283994577215677537201038900595146968005888073820870252330916266347253389631562369454081999018825000822262253277334756762979154845894444180801802536858518439306041288379756919196602869986811200829805712366823250749715351666388869825942017109904701642947169558656655936573260349020289966706667258994116279717012746902444389825848363572325008902218429896689062230161132203829756391876255851357342518157714909897383171109248063691314351801671865582769537636692218546500701071822836305746804850673814979442368990694121037260040923746947669969543223023721802048439353499156878595519816771658648794028297865757759218415329011361808718316871439518741494151359624103632322173359626412760171712345406403994788005146659519787318985774170079732823197249554545498404432742371207388167624477343011754714660345150351050540718186031787610716468763667648984934116674583539672550787170989791107926148406704660421509440013706351235913581380096207203728573204495051530485675784822449254426029055579948777745627914723676923697820476262701043789334487739721623559995993289135754944494993312419070064556604625944932984852027260926950936581332235290502735281039042688743056576203528266451613139655139507649812272326655204015137810621587919023288209797662776669087391410403900152444712222504944112276531268896800525805078277902592970800056439979120130828067664169223062908635629381851474630495124655299806146332341363555038433911799093728203137280807661416013844966553406196837082755082048686628873559915940351125841807650390643227245653553512267750043798941025398695847629464137787993305104310016882386664972606713241201316719601186650897499193935240784498604653530159707055152159247167340214417509990967216487135237075176713468649374435970710675550988474155501395480224282214305965201943997655460331917056258176762768350730335040958692807124142597308759941123134179862906285602716262032106325349758170053510585610921867688737677787687962884744961790206719306250818823478494314026595395606496529940183508945801155473203677398438996625223522578877936801030691859321422217379272688498979798183906471303601559161537000060342278259279775832356126961195465302614211000826555351504037975719389055730378747291195946103056677406108208955213682126221655463601984020267022940816235028387452546111258437283146887050585761961818416041368993591463174992716632641454531742808639488520402026854110369600295204629817841108929420471231603597019804339059614526310618375997154409723509317871610868340412024136134346101992326661023311380061095684531587683927007534208885403244431224216840338738664429541439130993256811047884214531954913248092931897032821195923432812479195690799673657439459201861104982336213672088392625106919571115774505887268067927564455297235022746570395516497735235751260568145124026035656484531741364388694007207901223238471744518159492069592839173809341390343115196540410871802561144750850320509201656443586238549822282944095917792110239163018871689707086606510517908718464882010838369370472564144459802292611760776326190402455415739974402892664120)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2356942552601718140628943666771557527532374655127398748705505864969527492871466546795028495418135242242895585340526792018676882190390,15456547098337427142792368321410148878242018991064787826557087438443459906351716807595251432524534375362787,14605444096309861542780540254795044899284097796675332353861563073644452099309890160564157762954158799958254,14605444096309861542780540254794140052555793702115621003292168442970860749824276927063169234599020853309679,15306484200611514260685019688612063111607868742750066307715865031572527605503667299340163619219384779780344,15004118660684602786843710320976570907148803862943681334225818535687543633817345764585642126310021173195007,4605853698745472982067619056220422700239442908956547160898192953229884415838146779764469453196971810521985306,69610099753258913755914294644897024154441954482387520288502778847860967320536707213391782797057740412205571900488357622151,35121180900955757953873998915321577208368891219820992147687237426911336650834436629843343035333370815386414725713476911739289,1631362118698151715594135712719833208242835389757108643,37731153500122914669097935308557702760360411976805383502861624693485752568520863496873813153648555315568392122823,15456547098804768021993898981875929936282771764129084089246552531264764742529071374844514431515538506232265,1047614188632283581173508332938881935541602986353468001811089614366901772693772751405217291376367841974567833809379,8498302571952457117171013469721479097362566147399619344476431450951050757381389259006580158112492131043016843234226666,575864912907254113634651034808390974871906121841875491061557867707914086345973160248701081359503134365363065989601449820140011,4671991311242832883510144049253314832400094743000247218148602705681736785335427592966256147362138991144482314141406143501180187135]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 45727352315994048438335494930214431538563532809224779238686805389458600198839483497100665348144762624832662513654927500259298211579815445412962307556327976974938728365235723446979555700836006843039228522561482795302530510906143670381647075406071525196484783498343721410575739772749618378990026751816764990440231480212867699385216572951718413027408134748828284003850369073354176053390697841330895505093394613179005891668958127876256557118041811842360606267813507762252159028099427035856725945745634529804114922506850860875893787629921178481658718875900814250025504103579995951236905462151404120196514150776671719068124882116754403619556530115931047812003976627516395237994484743448645811516502111053501484758782058155665421158933191159801169064953928096814608173412464007049101858217681593084760449058848795872544325439901178479854175752234917371782377429756044986283242454828644241185903901343562789860302447807648389303388898417307249326956038337318384249117181934486143660763157690599083647412035229202094334470536725021303842090643246729475186933215608048726327610929432241330878105088717911107256791316332635628335581446842161483842816475246085008831572516271223967127601142394637226090234657712751090108150567129212381603785660849453804511881694319289662271521821213575634846980896376098261238470517963154504454947912250538297757644118158538239092897676703713112860469524112541059478465257307208515197647176317080578137909293184973914284557420313024459280597912847833543645911263376323762489555646670051124766649884303673317341513528021628137482016589845969399200790796451025482667580859990794680851830500647756895315521318746896289752731088757811236228078398197450501296934552308819392846320009295271280041851372108004623749725653391724478487750478737112552910322057266229327743400158720844532794065771027458585372958427865976827016734606670789004809677475285167682162725824270806185848950995845173300999339422134020054471904770184209690594382938024133994117162508081550885467537655927233513212184088429755034329768573784563874602439442388656181406651556359939168861257813906498013918388383753007726274411980236849374857166746254863055068847493505849025653345115998358377631705631278882152387529059583614976323260439578926208580471881470593791143013174416669157648291009181645192750794952437569979084929570583261579724416210919576088232575500476309939651163054668807604715253882562428319452729250539244995032866614715440439264763875567370988629804957462943752002599970314481860239076143469454515595998996757297914840949598555117578699513779594334962036340407761041193534992036900325579683495840722891207549240264673273785640842841540189824677619591503667888925616099159431785074920325512585256455195476286884064553723003475795187304390760776987745733627310373636069863498759922355802573001485160591311081350391719205474090181618091972843221096570672438403593046232537328948656412344294)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [562238000335140744881726157609930394302241601267812538931084697901435511070061505651159093765548307231332,68632568400285735459143208219761652847509208182736778734146259565307344060635735455629330008797983686,68632568400285735459143207314914924556580292358410674788426079837000424226787894148247047134999851975,68632568400285735459143207314915018918039131942971162165133853588265132461776108905884310860984333256,45865034995277687467647659900838749223208446502280712643121001352379128366937321246246412297826540083127389832659230429131775]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2346784219190090316871780184177680190040620099589616644832212867767532018575507038675075630372336709284350359309822227423468888605756972618075481427572590460402641355560053402490152849493600059331432668729492203907899233316660960646667286627323796406577133110668928890644604251779680219950490830212090989087061249277054984687893433214488765806568411840432989371888630497760795073359670753111846718074737859376427694675014579740016326342022345667009092969561017109365576247503895593961653061364119924301068153357769774190511706216141849287418419237735983715466513201966377878924735115069451576428554307098421302495934341639271223895166639011160080823049891046040636380310718903880893597754595691498133964733480844508839913703605662445292594659570351198570650921462308492041677422077116687176172003006317867000564612356364552026743815540218854290674513683019121725295340620983396802515373678308004179832362522295838474506670027465116517138496749778123942452215817535834660661754863250647419205223463472357408227287363199217957613211507547210868648390524259568373694818687518037360936302016225667706869294196095408812096123960150718292055090647725169224798362287414453495535865825629820211591146818853562781382314732844204811816956981725426186042998006781929423123741644463778964627663676912085337704537695566476703301261893533209201378006776474207387473981921312134048790992192109981485462801863011373028573222642679562839967444950677120389293961896331467143309920541374733814074962643465024460990118741456188137412768906525030319563344897725240430581780357053301210190512597207749078735505960345979510693107634746765969699967531945507483874235417534890130135399681991444213605848551040962752386572769496884778514154321791066949132721084189426012028725591419668570277289522451134845755300507659602888021561498477520335430560562587119365691052162714669744680247117614452530501402700679040740806112274628402086879697015579720542428527408907624982510406342132580560904090566497187472311357954401284081521391863620671852662524061304654652358322006984688462868884168870447715819527300862966297310627912880348849688032536352216900564187681704056164413780030805671818045081370471659977068005363231196706406196938562018630508751071473005440291999587976668508956005644507062102526706795223870786267075250568411902733966669436548613801124470858314921883776421882738519996290704565617470305384705975876797114872473294056767194178094203773958295755381339769232962320099303548483109129720329709200225176024929319426305202269516841457484809168624585444774037534635730904222520740238487805025559724447636743246531312999585471872579066014416954628448409956323982372327651115772872934850806260507572898345589835459703430887561154874679979142257983097363897862120785437472495858827495480985047891600288479397094051835896296200966748593498419303958337716040164655857861394545031895232984183969742660008341001547862347631721452192593338059300440521165626263256417)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8377999072300504816789942299183950749928545955979761882265086178461652642504712798663336528032780]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 13 s18 13312 (Replay.Compact.unpack 13 13312 2776991809378887675984511677886111085060693772382422996304205395311545)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496749385265859338144397062978178828037819095421289096 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13324
  rw [show get s19 13324 = 3618503004345730155203496749385265859338144397062978178828037819095421289096 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496749385265859338144397062978178828037819095421289096)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = true)
    (b31 : f 31 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496749385265859338144397062978178828037819095421289096 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496749385265859338144397062978178828037819095421289096 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=32 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=62 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=140 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b16,b22,b26,b28,b31,b32,b49,b51,b61,b65,b70,b76,b77,b80,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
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
  have b28 : plus l z d 28 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b31 : plus l z d 31 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 31 = true ↔ (∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 30 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b16 b22 b26 b28 b31 b32 b49 b51 b61 b65 b70 b76 b77 b80 b86 b90 b102 b113 b125
