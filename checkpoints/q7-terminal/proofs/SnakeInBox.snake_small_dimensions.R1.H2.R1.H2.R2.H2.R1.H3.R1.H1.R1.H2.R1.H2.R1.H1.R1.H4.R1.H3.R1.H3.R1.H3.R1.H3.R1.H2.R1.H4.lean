import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 4522433))) (.fork (leaf 4489617) (.fork (leaf 4243765) (leaf 138003676356763)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 18 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 56628540203047))) (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 4506053)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 52615184480) (leaf 55597677))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4325721)) (.fork (leaf 16404059292234702979) (leaf 139104396091565))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 28 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 462973264647) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)))) (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (leaf 434381398715) (.fork (leaf 4292977) (leaf 21441080778755))))) :=
  ⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 2 4 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 56318661))) (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659)))) (.fork (.fork (leaf 96211495673895) (.fork (leaf 55794309) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)) (.fork (leaf 440421933773) (leaf 1074605100974805312646807699506))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4473219))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (leaf 114908697043081) (.fork (leaf 54860307) (leaf 123709085524113))))) :=
  ⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 139105066770555) (leaf 124807926014083))) (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 52828443)))) (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4506095) (leaf 467537224469))) (.fork (.fork (leaf 70926621089857) (leaf 85218258280467)) (.fork (leaf 460020114175) (leaf 673))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 89618989211651))) (.fork (leaf 96211495673899) (.fork (leaf 455724622579) (leaf 42817151055)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 123710025097375) (leaf 4506097))) (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 99509627953203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 102815008776219))) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 58384681) (leaf 72020360486915))) (.fork (.fork (leaf 97318390046765) (leaf 51809779796)) (.fork (leaf 55450203) (leaf 42334217805837))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 57285435) (leaf 4407727))) (.fork (leaf 851768032564776548909739212824) (.fork (leaf 141304224686273) (leaf 4325659)))) (.fork (.fork (leaf 16079800114231795843) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 4587983))))) :=
  ⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 96214717030447) (leaf 70927023808577))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 4407775) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 4538779)) (.fork (leaf 48453926946) (leaf 129207851573347))))) :=
  ⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 137996964618299) (leaf 139105067229307))) (.fork (leaf 47832447049751) (.fork (leaf 4571585) (leaf 49796268086)))) (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 70926889525313))) (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 871577491081897872010833952800))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44964896879) (.fork (leaf 44535523156041) (leaf 96210421899303))) (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 55614063)))) (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 57465681))) (.fork (.fork (leaf 67626206978075) (leaf 4325683)) (.fork (leaf 123709622493337) (leaf 107211712913411))))) :=
  ⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(monoC true 26 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675)))) (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 123709085573265) (leaf 1252872095844639916863203786938))) (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 453979579121))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 623) (.fork (leaf 1178595087991454503741959667804) (leaf 53205321))) (.fork (leaf 53330676293661) (.fork (leaf 4358513) (leaf 62125695672361)))) (.fork (.fork (leaf 16516610251866202171) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 70927023349823))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489679) (.fork (leaf 1242966761957119472988094644342) (leaf 58203051))) (.fork (leaf 457201197817) (.fork (leaf 647) (leaf 57662313)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨(incC true 17 35 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48051224604) (.fork (leaf 127008828317795) (leaf 137997233119323))) (.fork (leaf 4243795) (.fork (leaf 140204578660475) (leaf 70926889607261)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 53330676293663) (leaf 57105189))))) :=
  ⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403384741935) (.fork (leaf 35737416622125) (leaf 85218258542619))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 45636067449)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 53332690018391))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96214716899371) (.fork (leaf 53823291506) (leaf 641))) (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 57613155)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 99509359501333) (leaf 4432411))) (.fork (.fork (leaf 4374813) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 120406926319643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464449839883) (.fork (leaf 4325697) (leaf 129207986053219))) (.fork (leaf 4358441) (.fork (leaf 137997098901619) (leaf 58384693)))) (.fork (.fork (leaf 72020360519683) (.fork (leaf 4588027) (leaf 52212482138))) (.fork (leaf 118208171548823) (.fork (leaf 95117218521101) (leaf 631))))) :=
  ⟨⟨⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 713101823203226734181224742928))) (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711)))) (.fork (.fork (leaf 4506031) (.fork (leaf 141303956250817) (leaf 123709622509721))) (.fork (.fork (leaf 18143888236565) (leaf 16516663028424859803)) (.fork (leaf 105015642808479) (leaf 124801482776611))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 931005867408065628105368862776) (leaf 58399683))) (.fork (leaf 11545476112387) (.fork (leaf 70927023611969) (leaf 85214097530891)))) (.fork (.fork (leaf 70926621089897) (.fork (leaf 16079734143533146123) (leaf 119307280507029))) (.fork (leaf 458543538941) (.fork (leaf 655) (leaf 53959077))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 18 37 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 101716972740661) (leaf 56908557))) (.fork (leaf 4424129) (.fork (leaf 133605897822307) (leaf 55073325)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 4506001) (leaf 101716973494325))))) :=
  ⟨⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 70926889525345))) (.fork (leaf 4506055) (.fork (leaf 16079778123998781467) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 56628003266567))) (.fork (leaf 473846227747) (.fork (leaf 61026049810471) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 35737953558581) (leaf 68727329169461))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (leaf 4243763) (.fork (leaf 123709622493385) (leaf 80823433846787))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)) (.fork (leaf 16516663028425121947) (leaf 56531679))))) :=
  ⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374))) (.fork (leaf 4309361) (.fork (leaf 132507192074449) (leaf 35737416605737))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 58186665) (leaf 62129453998121))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (leaf 29140078370853))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 99509627953173) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 54876693) (leaf 132505178546321))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 8 (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (leaf 55253571) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (.fork (leaf 105015105675311) (leaf 4588031)) (.fork (leaf 70926620958785) (leaf 85216110796811))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 45501833335))) (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)))) (.fork (.fork (leaf 107211175518211) (.fork (leaf 4587989) (leaf 639))) (.fork (leaf 140202833862815) (.fork (leaf 114912455172233) (leaf 4530727))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40134925950983) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4325661) (leaf 16480616639220310139)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4260161) (leaf 4588001)) (.fork (leaf 114908697059469) (leaf 4276521))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384685) (.fork (leaf 72022507970563) (leaf 4358525))) (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 629)))) (.fork (.fork (leaf 4210999) (.fork (leaf 16228362279233740827) (leaf 4473241))) (.fork (leaf 140200686117039) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(endC h 21 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 58383297) (leaf 70927023743073))) (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (.fork (leaf 56628003282983) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 56892171))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (leaf 137996964552795) (.fork (leaf 139105067163771) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425))) (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 15935627749403353115))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (leaf 54122937) (.fork (leaf 1143928535577245169356555534414) (leaf 53331750412365)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (.fork (leaf 53582199) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 67626341195803))))) :=
  ⟨⟨⟨(monoC true 19 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 8 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89620063739907) (.fork (leaf 4227357) (leaf 16476099295160590435))) (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 58384669))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72018749874179) (.fork (leaf 4407803) (leaf 4309293))) (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 4391281) (.fork (leaf 122606218076311) (leaf 57269049))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4243739)) (.fork (leaf 16512106102483017787) (leaf 4506089))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 4506063))) (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 70927023808625)))) (.fork (.fork (leaf 15976151900248694787) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 85221614641283) (.fork (leaf 827006209390692394298373619726) (leaf 136905641074869))))) :=
  ⟨⟨⟨(monoC true 20 7 (by decide)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 1168690358751333830316596461656))) (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 48185458718) (.fork (leaf 54431396159491) (leaf 127008828055651))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 55024167)) (.fork (leaf 137997233119291) (leaf 140204578398331))))) :=
  ⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (leaf 69825498701855) (.fork (leaf 467805692693) (leaf 66526963769417)))) (.fork (.fork (leaf 4456919) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (leaf 15935667331822084195) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 96217938927759))) (.fork (leaf 124805778268291) (.fork (leaf 4235779) (leaf 55777923)))) (.fork (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 140202699579551))) (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 68725987057741) (leaf 99513654485043))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 4358465)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))) (.fork (leaf 141303956185305) (.fork (leaf 58384695) (leaf 72022508003331))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel)),⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 757673105447744466510940487698) (leaf 16512158879041675419)))) (.fork (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 478410187567) (leaf 37933755179011))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 85216110813211) (leaf 16084264681195659291))) (.fork (leaf 55990941) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 442032743119) (leaf 4440565))) (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 466194883345))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 18 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),⟨(incC true 7 14 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 28 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (leaf 139105066262651) (.fork (leaf 58384765) (leaf 70925010083873)))) (.fork (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 16512158879041937563) (leaf 72020360470531))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 53188935) (leaf 4334095))) (.fork (leaf 57252663) (.fork (leaf 120406925860891) (leaf 16512123694669062235))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 5 (by decide)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 7 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 66527500509225) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 4473271))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43354087511) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 472235418401) (leaf 51132995575837)))) (.fork (.fork (leaf 99513654517813) (.fork (leaf 4407707) (leaf 54893079))) (.fork (leaf 132506252353681) (.fork (leaf 137997233119339) (leaf 58384719))))) :=
  ⟨⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (leaf 50467438656) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))) (.fork (.fork (leaf 131404458745903) (leaf 26941189365801)) (.fork (leaf 70926084087873) (leaf 16404006515675783203))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (leaf 679) (.fork (leaf 34638307647519) (leaf 54155709)))) (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 53689057392))) (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 4555249) (leaf 132504104607917))) (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 4342045)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 54712833)) (.fork (leaf 4309289) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286777859) (.fork (leaf 95118829920301) (leaf 4555259))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 100615985504407)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 4440541) (leaf 53385567))) (.fork (leaf 713101823203226734181090525200) (.fork (leaf 67627683438643) (leaf 53332555735117))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 478275953455) (leaf 140204578824415))) (.fork (.fork (leaf 70927023743041) (leaf 85214097530899)) (.fork (leaf 16084238292916330507) (leaf 132506789388489))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (leaf 67623924949019) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 57809787) (.fork (leaf 762606125262424593148619816980) (leaf 4473305))) (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (leaf 58384753) (.fork (leaf 139105067032699) (leaf 124807791796355)))) (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 53332690001999) (leaf 40266702889)) (.fork (leaf 52642485) (leaf 57072417))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 55 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨(incC true 0 1 1 (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889))) (.fork (leaf 85216110796819) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 443375084243) (leaf 62127843434573))) (.fork (leaf 57990033) (.fork (leaf 76424849481731) (leaf 61027123585067))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 8 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))) (.fork (leaf 66524279136309) (.fork (leaf 4292897) (leaf 4489713)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 4243741))) (.fork (.fork (leaf 87421577420827) (leaf 4227369)) (.fork (leaf 4325753) (leaf 72019286745091))))) :=
  ⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4358445) (.fork (leaf 43435608825863) (leaf 454113813233))) (.fork (leaf 42334217674757) (.fork (leaf 625) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (leaf 16084304263614980227) (.fork (leaf 4424089) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538831) (.fork (leaf 58219437) (leaf 96211495673871))) (.fork (leaf 70927023808609) (.fork (leaf 15971647750865510403) (leaf 649)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 99509359386645))) (.fork (.fork (leaf 4563499) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (leaf 58384737) (.fork (leaf 72018481422339) (leaf 138005018534011)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 4440501) (leaf 4260209))) (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (leaf 113810124972175) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 66528037642313) (leaf 119311441272983))) (.fork (.fork (leaf 43433863536647) (leaf 643)) (.fork (leaf 53762445) (leaf 54429248413699))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel)),⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (leaf 53332555702301) (.fork (leaf 4506057) (leaf 120406926254107)))) (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (leaf 34637770743847) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 141303419248833) (leaf 99517815234611))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 62129856897071))) (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 70926889590881) (leaf 85218258296859))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16079760531812474907) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 33538661785629)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 473711993635) (leaf 138003542139035))) (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 4522433))) (.fork (leaf 4489617) (.fork (leaf 4243765) (leaf 138003676356763)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (leaf 56007327) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 442166977231) (leaf 56628540203047))) (.fork (leaf 57842559) (.fork (leaf 130303738880045) (leaf 4506053)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 52615184480) (leaf 55597677))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4325721)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (leaf 54516201) (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)))) (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (leaf 434381398715) (.fork (leaf 4292977) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 56318661))) (.fork (leaf 689) (.fork (leaf 113811198713999) (leaf 124806583574659)))) (.fork (.fork (leaf 96211495673895) (.fork (leaf 55794309) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)) (.fork (leaf 440421933773) (leaf 1074605100974805312646807699506))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 4473219))) (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (leaf 114908697043081) (.fork (leaf 54860307) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 139105066770555) (leaf 124807926014083))) (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 52828443)))) (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4506095) (leaf 467537224469))) (.fork (.fork (leaf 70926621089857) (leaf 85218258280467)) (.fork (leaf 460020114175) (leaf 673)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 89618989211651))) (.fork (leaf 96211495673899) (.fork (leaf 455724622579) (leaf 42817151055)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 123710025097375) (leaf 4506097))) (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 99509627953203))))) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 102815008776219))) (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 58384681) (leaf 72020360486915))) (.fork (.fork (leaf 97318390046765) (leaf 51809779796)) (.fork (leaf 55450203) (leaf 42334217805837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 57285435) (leaf 4407727))) (.fork (leaf 851768032564776548909739212824) (.fork (leaf 141304224686273) (leaf 4325659)))) (.fork (.fork (leaf 16079800114231795843) (.fork (leaf 56367819) (leaf 106115691307167))) (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 4587983))))) (.fork (.fork (.fork (leaf 476933612333) (.fork (leaf 96214717030447) (leaf 70927023808577))) (.fork (leaf 15976165094388424707) (.fork (leaf 106115288719541) (leaf 43756789853)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 4407775) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 4538779)) (.fork (leaf 48453926946) (leaf 129207851573347)))))) (.fork (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 137996964618299) (leaf 139105067229307))) (.fork (leaf 47832447049751) (.fork (leaf 4571585) (leaf 49796268086)))) (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 70926889525313))) (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 44964896879) (.fork (leaf 44535523156041) (leaf 96210421899303))) (.fork (leaf 4440533) (.fork (leaf 66527500754985) (leaf 55614063)))) (.fork (.fork (leaf 31339772813353) (.fork (leaf 53565813) (leaf 57465681))) (.fork (.fork (leaf 67626206978075) (leaf 4325683)) (.fork (leaf 123709622493337) (leaf 107211712913411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675)))) (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 123709085573265) (leaf 1252872095844639916863203786938))) (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 453979579121))))) (.fork (.fork (.fork (leaf 623) (.fork (leaf 1178595087991454503741959667804) (leaf 53205321))) (.fork (leaf 53330676293661) (.fork (leaf 4358513) (leaf 62125695672361)))) (.fork (.fork (leaf 16516610251866202171) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 70927023349823)))))) (.fork (.fork (.fork (.fork (leaf 4489679) (.fork (leaf 1242966761957119472988094644342) (leaf 58203051))) (.fork (leaf 457201197817) (.fork (leaf 647) (leaf 57662313)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 99515801968661))))) (.fork (.fork (.fork (leaf 48051224604) (.fork (leaf 127008828317795) (leaf 137997233119323))) (.fork (leaf 4243795) (.fork (leaf 140204578660475) (leaf 70926889607261)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 53330676293663) (leaf 57105189))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131403384741935) (.fork (leaf 35737416622125) (leaf 85218258542619))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 45636067449)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 53332690018391))))) (.fork (.fork (.fork (leaf 96214716899371) (.fork (leaf 53823291506) (leaf 641))) (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 57613155)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 99509359501333) (leaf 4432411))) (.fork (.fork (leaf 4374813) (leaf 4456905)) (.fork (leaf 16228415060087103611) (leaf 120406926319643)))))) (.fork (.fork (.fork (.fork (leaf 464449839883) (.fork (leaf 4325697) (leaf 129207986053219))) (.fork (leaf 4358441) (.fork (leaf 137997098901619) (leaf 58384693)))) (.fork (.fork (leaf 72020360519683) (.fork (leaf 4588027) (leaf 52212482138))) (.fork (leaf 118208171548823) (.fork (leaf 95117218521101) (leaf 631))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 713101823203226734181224742928))) (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711)))) (.fork (.fork (leaf 4506031) (.fork (leaf 141303956250817) (leaf 123709622509721))) (.fork (.fork (leaf 18143888236565) (leaf 16516663028424859803)) (.fork (leaf 105015642808479) (leaf 124801482776611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 931005867408065628105368862776) (leaf 58399683))) (.fork (leaf 11545476112387) (.fork (leaf 70927023611969) (leaf 85214097530891)))) (.fork (.fork (leaf 70926621089897) (.fork (leaf 16079734143533146123) (leaf 119307280507029))) (.fork (leaf 458543538941) (.fork (leaf 655) (leaf 53959077))))) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 101716972740661) (leaf 56908557))) (.fork (leaf 4424129) (.fork (leaf 133605897822307) (leaf 55073325)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 4506001) (leaf 101716973494325)))))) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 70926889525345))) (.fork (leaf 4506055) (.fork (leaf 16079778123998781467) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 56628003266567))) (.fork (leaf 473846227747) (.fork (leaf 61026049810471) (leaf 52883652708))))) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 35737953558581) (leaf 68727329169461))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (leaf 4243763) (.fork (leaf 123709622493385) (leaf 80823433846787))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)) (.fork (leaf 16516663028425121947) (leaf 56531679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374))) (.fork (leaf 4309361) (.fork (leaf 132507192074449) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 58186665) (leaf 62129453998121))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 645) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 99509627953173) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 54876693) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 48934106603603) (leaf 140204578857083))) (.fork (leaf 124808194449539) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (leaf 55253571) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))) (.fork (.fork (leaf 105015105675311) (leaf 4588031)) (.fork (leaf 70926620958785) (leaf 85216110796811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 45501833335))) (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)))) (.fork (.fork (leaf 107211175518211) (.fork (leaf 4587989) (leaf 639))) (.fork (leaf 140202833862815) (.fork (leaf 114912455172233) (leaf 4530727))))) (.fork (.fork (.fork (leaf 40134925950983) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4325661) (leaf 16480616639220310139)))) (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4260161) (leaf 4588001)) (.fork (leaf 114908697059469) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 58384685) (.fork (leaf 72022507970563) (leaf 4358525))) (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 629)))) (.fork (.fork (leaf 4210999) (.fork (leaf 16228362279233740827) (leaf 4473241))) (.fork (leaf 140200686117039) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 58383297) (leaf 70927023743073))) (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 67624193450011) (leaf 53942691))) (.fork (.fork (leaf 56628003282983) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 56892171)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (leaf 137996964552795) (.fork (leaf 139105067163771) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425))) (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 15935627749403353115))))) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (leaf 54122937) (.fork (leaf 1143928535577245169356555534414) (leaf 53331750412365)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (.fork (leaf 53582199) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 89620063739907) (.fork (leaf 4227357) (leaf 16476099295160590435))) (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))) (.fork (leaf 132505178595473) (.fork (leaf 4301323) (leaf 58384669))))) (.fork (.fork (.fork (leaf 72018749874179) (.fork (leaf 4407803) (leaf 4309293))) (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 4391281) (.fork (leaf 122606218076311) (leaf 57269049))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4243739)) (.fork (leaf 16512106102483017787) (leaf 4506089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 4506063))) (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 70927023808625)))) (.fork (.fork (leaf 15976151900248694787) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (leaf 85221614641283) (.fork (leaf 827006209390692394298373619726) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 1168690358751333830316596461656))) (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 48185458718) (.fork (leaf 54431396159491) (leaf 127008828055651))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 55024167)) (.fork (leaf 137997233119291) (leaf 140204578398331)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (leaf 69825498701855) (.fork (leaf 467805692693) (leaf 66526963769417)))) (.fork (.fork (leaf 4456919) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (leaf 15935667331822084195) (.fork (leaf 1208304440598833875863278518376) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 96217938927759))) (.fork (leaf 124805778268291) (.fork (leaf 4235779) (leaf 55777923)))) (.fork (.fork (leaf 43085619283) (.fork (leaf 66524279119913) (leaf 140202699579551))) (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 68725987057741) (leaf 99513654485043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 4358465)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))) (.fork (leaf 141303956185305) (.fork (leaf 58384695) (leaf 72022508003331))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 757673105447744466510940487698) (leaf 16512158879041675419)))) (.fork (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 478410187567) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 85216110813211) (leaf 16084264681195659291))) (.fork (leaf 55990941) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 442032743119) (leaf 4440565))) (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 466194883345))))) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (leaf 139105066262651) (.fork (leaf 58384765) (leaf 70925010083873)))) (.fork (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 16512158879041937563) (leaf 72020360470531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 53188935) (leaf 4334095))) (.fork (leaf 57252663) (.fork (leaf 120406925860891) (leaf 16512123694669062235))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 66527500509225) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 43354087511) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 472235418401) (leaf 51132995575837)))) (.fork (.fork (leaf 99513654517813) (.fork (leaf 4407707) (leaf 54893079))) (.fork (leaf 132506252353681) (.fork (leaf 137997233119339) (leaf 58384719))))) (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (leaf 50467438656) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 911196409186092210184164016176) (leaf 467671458581))) (.fork (.fork (leaf 131404458745903) (leaf 26941189365801)) (.fork (leaf 70926084087873) (leaf 16404006515675783203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (leaf 679) (.fork (leaf 34638307647519) (leaf 54155709)))) (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 53689057392))) (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 4555249) (leaf 132504104607917))) (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 4342045)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 54712833)) (.fork (leaf 4309289) (leaf 137997233135739)))))) (.fork (.fork (.fork (.fork (leaf 72019286777859) (.fork (leaf 95118829920301) (leaf 4555259))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 100615985504407)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 4440541) (leaf 53385567))) (.fork (leaf 713101823203226734181090525200) (.fork (leaf 67627683438643) (leaf 53332555735117))))) (.fork (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 16223858129850556443) (leaf 138004750229731))) (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 478275953455) (leaf 140204578824415))) (.fork (.fork (leaf 70927023743041) (leaf 85214097530899)) (.fork (leaf 16084238292916330507) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (leaf 67623924949019) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 57809787) (.fork (leaf 762606125262424593148619816980) (leaf 4473305))) (.fork (leaf 140203773255855) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (leaf 58384753) (.fork (leaf 139105067032699) (leaf 124807791796355)))) (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 53332690001999) (leaf 40266702889)) (.fork (leaf 52642485) (leaf 57072417)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889))) (.fork (leaf 85216110796819) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 443375084243) (leaf 62127843434573))) (.fork (leaf 57990033) (.fork (leaf 76424849481731) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))) (.fork (leaf 66524279136309) (.fork (leaf 4292897) (leaf 4489713)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 4243741))) (.fork (.fork (leaf 87421577420827) (leaf 4227369)) (.fork (leaf 4325753) (leaf 72019286745091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (.fork (leaf 43435608825863) (leaf 454113813233))) (.fork (leaf 42334217674757) (.fork (leaf 625) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (leaf 16084304263614980227) (.fork (leaf 4424089) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 4538831) (.fork (leaf 58219437) (leaf 96211495673871))) (.fork (leaf 70927023808609) (.fork (leaf 15971647750865510403) (leaf 649)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 99509359386645))) (.fork (.fork (leaf 4563499) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))))) (.fork (.fork (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (leaf 58384737) (.fork (leaf 72018481422339) (leaf 138005018534011)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 4440501) (leaf 4260209))) (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 4366867) (leaf 46173003905))) (.fork (leaf 113810124972175) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 66528037642313) (leaf 119311441272983))) (.fork (.fork (leaf 43433863536647) (leaf 643)) (.fork (leaf 53762445) (leaf 54429248413699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (leaf 53332555702301) (.fork (leaf 4506057) (leaf 120406926254107)))) (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (leaf 34637770743847) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 141303419248833) (leaf 99517815234611)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 62129856897071))) (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 1262776220732490710621275799678)) (.fork (leaf 70926889590881) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 16079760531812474907) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 33538661785629)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 473711993635) (leaf 138003542139035))) (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,212692057483930019773614647058216423457,61012657446417443157702017767968813,15575365796859951,127596536662731886676,955101107435453978611802,958347734392426859696219,1611688953327247546187051329411645689663589,14383355602767974,534321343735171469670475871545299060,127596536630518583419,116292382422731106390140,8451416384296620163979120767,2520761214370643857659362973193361171407852240965783,38133178422389894449331625460338843,8451416384296690532723298461,559878120757257931113495510918467773,534221862874826964826637699710554309,212692057335377215059296949878408515784,126803903128046244050,147384471763,8212023098997335974059544796,3822993396831870252159535780061,4476666848432160529054060122334,36775956703,45366939872,49125495009,51273240802,51810177251,52884050148,53420986597,53957923046,55568732391,56105668840,56642605289,57179541738,58253414635,59327287532,59864223981,60401160430,62548906223,64159715568,64696652017,66307461362,66844397811,68992143604,968393193505261845844214,971639856491031745892599,1901354979576,1907260625145,8451390126077147916300030221,127989809984170758415,70363060031578063471875343061273,15624128417435945,15575371702440234,1038482444534174224814381,8507328170868614942659023176,8451416384314775299976958291,567325449876820817689173205617578357,303476245283290184458277242,955101557795416715661691,535943936503463602277570936607707522,14334971185566083,35977850630873488849076213317991452792426893,1761687081358,65232436786385990002377797505427,146312696212,125911208341,150605435286,148996395415,145238757784,955102134256169019085210,54766539164,297762730938119461884599640019138285982,121467850038112489887,534159391468684467396445190305714594,118260847290719539620,121467608145554379178,117432083801528930745,4377205961605675264886958593551009681871,121503834853592469970,298430265989197074789641270440882180568,4586566354429101257452281882572462297591,252573684006177816238196290913606439416,534321343735171469094015119241875963,4481365632713350881602562062035038867967]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 240173239014964282352050236494238005720631188981622422948469691294549055774364767716272640253250301420856275063965753712083004685796532978278780813653276140248522370016812639619414942268169608803274137420307997011311139583028994147279530939011878189813141103534347848080776555724967996255595705586589921987568476334335250966651243474719095737861891926232709218806349253453642452165455076741761533661805466621779907131744163515725773253619620448364289186481377652700636183062810420448155030661015417992809475661527311800651953501122150310391299996634515950142880227235484748493392013296421152048252395663732740442644172855608967588840975145888797097762768972761786526641695248608883755015855340664377212815189036988953496526768046870495355405715667544633384690504359330203741480150760967806662491373267026538780755607011442694703833546875797870600378690523557994841800926704408720473063512896223804683277544821706431148657055942991177922762291190113900112876349340154670144804702993556875703624134167574678972537874178404745550137378277753896381549380423778914579401036482949036355532264722565175520396490748216079855610769549387924292825301625908416952796451190611315345076109045227541363529761075941341841190861548132151532425614740548111696608856970443671390255756374728966245775769753639928073081889567750986716194210545516199631038810056304843135986647517692965159205761334416993061692615295535009552685404992743607515606000962343715007043840003098635430234689148048796773487430220073327689335005129632068773736532498834744173547662214214260781071304643551638526420220951505347333901115232425187855656858639962948564368165021886955792346598438828605307057978052531291334435366860111224173135782075690809162310975096130023060492280308171455716265718225670970618983874551032817063431659848450405094197821260319182594858237772418695894609820764941371867282460614631947213172219116285290153399781946641129280886973596656230587698883123877808777256921208238506110734435007855375401739649310431669918181615055385772804648180131928405851640331036847040895173760788949388748166731252304435215664688013256640919525850439420321495867521620257191162867967718730588227855673914323904408527225540141613302637132285929112494659336254982923625307948500722863780458229892584001716967294443666231789381573803412523418129763130233937562812249698878286755076768487208031080938412560282618655122726362664706399795759694367817141324506686007197789821839136776275563005761709665224221986535115457026927729180429759202381770242228491696474057413352593974511692739756924137628480714366919713028063046759395714634149045949508247639204947053508739170017378489444149809374451535707942963109807477891773091145262632530496434126694172103572724581206950717515019575118061347811973725252885572729770448894553400754669977732105280095838038218533259549267000265314234907348065196361626630384476056186165433982260609710357274121075450314895164609802888506841009801031375417358984427867344843075726782255592674277163899842041786312800740481132840006562095050668708519021090866815114232119800123495793240871216650833580038422687805176133305225480770756109907507824713309006466630)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [546983182625080778814998620563149316,567244319581955947308330195986780704,148461097576,142019304843006672461792307577613645725559239276099615982719631,3644632100508856551023087981209,328339924373105307060460657119346496154,15324652449206942,1797660381857,15320253865824931,145237709482,311057201673539447808240220712296157875,150605697716,148997968565,567164715057864448183450861143331512,1846523040441,121503641340619854524,1834710438589,15223485031092936,25151980588367353846827924534792905,14682447462109900,121467801659600868045,15421421283807951,148459786965,123125328636371276502,119089606531404501721,126764729727234609882,38682501290526603175637321275183071092642528,4721985020816235739213540194724495856356,70581075010332554258768285504232,147386045173,15025548778312440,28558890617733658046795812816556798,14928779943711505,122296565148254540562,127161046494980150036,1051739115552189626389269,126372767029025149720,545036269373536504115143668299567897,546821161032739108244619823184712474,128386126751916299047,8451413137669663191098037034,121503834854666343214,319034273459795795980923271568899969839,126764681347112178480,123918058929422537522,8451413137669733559842214707,121936281575574475572,150607008565,303082807363423605350829432214898611009,69235813985132034476676201386822,8533844405090736984523903818,1870148244299,41945271053836209382297112546186061,285804709538530755002259443106017907534,15122317612913487,69235813985132070505473220350801,271180767299596173712047713839458554706,70581075010332608579074835452758,225985960004830868458990729612585734999,15623750214062938,271179793743935201531046476141237637986,145237971812,35536663516926800410117125085893477,69235813991036703948119510979434,4736615763168766612058005986942802563948,120540926829,65443336313468968690506807743343,133427139440,36347989611633514874268631266464626,141476008819,69235818830280045900932190638968,549169008486529847832570688017601411,14590089022247812,303082401606292808860307489078749959046,297767761025218769955777777254577214345,121900248380509000586,244597423456874819511909412645270721419,25962682735907564155162430087795600,148457952155,115708826524,14827588903343012,249914985150582943811691784691282252710,4377674729290290404002019519846198383534,546815377376875566947975494476338102,37561895626732384739211792467493757958067139,36348613544294975356125141701497797,546977626750184466028324873293632455,1038482426519775446143946,36347989618887512621907166960292812,24015571421208787734643801228252112,7959590620239270255058326482,118657212436439765972,1798197318613,122296560900822832086,1051739561584473791108055,301819652241779611036573086726936753138586194921,576495316749756603471949587488773098,4646336825053666954309271387596708221931,1864239780847,8451390411280832438460290046,1845985383423]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 596965167442398849054884087459207061626001966792564508128284220500015122400729821604173592674369906504814102104607593721783473702827141837585449639400942428399033204668817980225736144561519431665179775264689227766546454514868129482142458964879122391534131777928710480513922657994868131853656949607463695502798249589408455242969645610699977974251303459579913918147310780639835516848684707467563204825800923946801681524943131220726528686754467037956878397309037328468252429513856863808765298148863073545754069429623435678863073669316931149899720369011387463726380468026299319260981000298251192046794976987535427668833251553966894443811189906023181836237388875466937748640073531942054109961479908676461655488244752987785969312592118643369708614924196306111294121005932812289826006240451990152425990567004925467405785334729671178916828501636538811808150752857782141642733069649816590395439566565684875951785086662103481471569951145837209940675404761457484572038555071435925523069880788016605057634648186045175541608588431267335333356054220772207720671311021592978838973401597708550149291251093037248820842671328144821098404131374616136547797590041074324651860797239416474140847091575976765002032988935236386442068272841761484046923785650916451548570931398194979415334737778727763389125554854110275615911483973748981731877617664237932454195203182270829200568139883829707822959702943610487199437988266363833366923293510003568257874392075173253008812367255431580466786545768516558569781242632519616542362950402053150438031523244550496082605573387244255930458177440547853249383238914903377223300389623022223188983320536299249912271524185231431568790716332597214527204253439743254180523677714055951264138527358501103062731978210195833659220031018116717789450828630570424462384468256124714661527369190542463291149895900124757948320395591906766030750321946432031497995601715739488284646739272155357698617242162473114947360405194888650722227748993970516983720064589359845906546353006298563330986006432413926136857842816233275006682138714865146813705733110034923864123377895840063351892793637215526170034028843815933185923910432263533335078231104800609480468496876825530424861201010488079769727392344003827273499134349379628016958862617814236132111029215920114888007920620800551023989185175168535685085484777055028283858120233436137761604640810744111527040690968791606147672087443952479294924261433915098157180241516584288570714991247587222236707705528158894920404204215816757037043865947785750801132113607867105275773719695144716243734546403581475326199749764568036150038527566678581837463012069882247547313877118643275418261731898680634756056052694159139662018578725369721481563525838175869939590326413403988416585253336509943991315656853511987346273418780790090907762209400157185020116358866329877622646174499147301153097265208206132484942103160004158672740894072773447319516761866165772420608032708560182338594849259418037680325288570952487618618126255115230915248199706215103902183816413795417583042128790114361463951917943096564012726071022188409555892364875359670010449550732343990439231176816671599009411726676262666240718790818697727697621991314080746416403325022037622967080337087277240093955882666199746236823448051286898622768059491773240729141824)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1845984662528,1845986104322,289507943566889115804889313389940405990035574066478024688155003094519649506333,1857798706206,140938351650,99062420515,271180036934751020713509114522490377254,1031694024579704590013482,133425566763,36843219267795362675362925625846749343093820,87698662417539290579647238662725874018695396103235,7932994252207748413214790731,3070233959825051595828614075468,8451637450077511537241461840,37484250259842012506902998250787937,961890536075294134080615,25151445798269497118827035401327721,546977953566354837368717446662427759,64551332811331583524060514063478,550709530694923200685221908374983805,128386078372599272580,550709530694924381276842625786287246,67641232361857360699619494958253,20254773994820844939352572342711846451363849751119369401,147385455816,20317630257239515417351093914435229551563122262671463639,17841908446492996087316962340215525562586240218,4337971620718603565688125330651,4393114347893774380113458561813904987358,65462505040969630341123549533411,274454940333379726998607082,37971137029051781328765050830296299,4833217761362263787724288038124,148459984121,123918058931033347323,27098230256904678569491392761140479,4912455596463784758257938601216,36348613544293647100473241506714882,303472702211391326654403847,303467979844908465599124748,36707106315266703734377986901804317361149197,8451637449356935600889206030,36347989608005851935651821093950735,2931588308253025844315112641809,297762730898501753850008627334842193170,30506536735829361033118351235912979,37970849813664483375029323816408341,25962603507745049944881226211824918,36348603640773775629367404450026775,36997363477330665144080504037938456,36997413008230420575052420924675353,24015403004543931401038843736167706,36348613544294975356118541141579036,25962752096817538778953089885312285,36348613544294089912409603643020574,25962742118342495460176383590798623,4912437462133768681051288769825,4516285764802221305012859180322,3307908780684086572792720856356,3644650234838908665829292250405,3486193907448908483640414967078,3486193907448872446047302980903,3644650234838872628229737813288,3644650234838908665822849799465,3723869935610413541557664486699,3486193907448908483642562450732,3486193907448908483642564023597,3486156430305742534773857850670,3486193907448908474844321944879,4674761435005335321266385851696,288462110706147077643479683010251003185,3723878398533908756920509666610,4516266421989107470946063881523,4516285765982812925730270483764,4753999269073784576075503768885,4753999269073820604872522732854,4635142516864261006841076127031,3406927058127680724413459469625,4833217762395335503453114078522,4575694797429831507103957062971,4575714140242945341170752361788,4753999269073820613668615755069,4912455596463820795857493038398,4912455596463820787054957565247,4912455596463820795851050587456,3367337155829644687171580990786,27585315112239720600590357585597763,38944613459447729001577547798943044,200236474558579816371931846038268112725488876131653,8451637450077511537240413513,1774036620618,1810011362635,1810548299084,1834173502797,1881960846670,1894310384975,44785719597174923942692205560665424,44461201043516497215909049540089169,44947978874004137306083783570953554,45435113311025921607346067968169299,372204610532911740553959383720701826388,42837340469862738669863241236419925,4736716620114328340358944851130610750806,342953480047288922475410613373931754839,352258076017783333585737262795894166872,350928848021998417712833455735613822297,578212002633638396551788109022762330,578212081861802091551879200240178523,38803245693227757678421519636638503999542620,2918428407213271075427887035313955492238685,146312959326,44217812128272677170821682524656992,44218069622222537542325996582737250,139865986403,139866051940,346276550036751212157670131024632616294,2836760639152245844196677129530331121489256,42269433000960491897992718200411498,42269690494910352269497032258491756,42269789607494636109080268566762862,138791327087,145239283056,145240069489,43893293574614250444038526504080755,359574185521410097615783656898723419509,43893650181148394655126076870432119,142548964728,142549751161,142551324026,2891205817859595998350817066719414035322236,43080907650892724086363831092516222,144159577471,144160363904,356910374003030539140900587506875372930,147386570115,147387094404,5437267208060006130627993769350,148458935687,148459656584,148459722121,148460836234,148461032843,45029465118952888198867122942449037,142012093838,142014453135,42918648374063510722972253082228113,547221897164575450549104420306556306,125539552712201344404,126332283006326478229,69235813992955435547764557419928,4540659061074092115039423811630672221594,4540659385592645773466222652380730725788,123125328637445150110,8615846824533484254498002335,118693294010553800096,119053577582696928674,123125280256248845732,302755973179337207716628131762640553980991739303,4569902563759190751883505828081927558569,4569903050537021239523704089207015314859,4599146553222119876367786105658270651821,124710789224084608430,125539504332078912944,308732703575593820312563752339672625246113994164,125503519518209742261,125539552713275217334,8424816474508384708024341945,127125013299914675643,127989761602974455228,121467801658526995902,119053577583770801600,119089610778836276674,120710959421247788483,536106255205041478798066194369844676,7991968198422224904444122566,543652193074331871110774166021543368,300704261058283284528558941824316353452202628554,36472992052585609469737219363277668569781710,2967424424514961720574726897470906058249681,4476666850645913948481252333011,27422946905149826026989548906583510,38620203875944978200125131056846296,38620203875945421084112486671422938,40080557174451331428278888808519131,36348613544294975356125141701498333,36348613544294975410179333151954399,25962128096456232452716146101065185,25962752021863695240988312292726243,25962752021863695186934120842270181,25962752021862809743218582783792615,38782482959815115313539482408293865,1611646414137130074417645222943598145803755,36835133924361464179372770690438637,40729564567581497429406656335910383,2874825740861781265827353191001615162217969,2967429742644047912125308513112351477241332,2836714115766636157919455234969257122534903,29856826167367814509814035403675129,212681753306747125441132805437084669436,51427535046832368612803520631548677414194703795435378766779901,532374232413220909309776935421842942,7936344328956106110583510527]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13676766869828143819338411515614146757888501084319563648395877347891863624392321523884293728811061035474597826983598843662218775896351055417657937744202033680137957026527745481153982581967102010975571600196285316570514926507427503393880801848138895809576875287953866207427293498489812438110525065082805835578307066311132500946075638476166397304210968316464921558596209823381752104574155905849872566556862076777723644587127466196952572386567727818238231095389015930967249597443196584407440593561296143688628548251703773364702251399728532291852720886247960195895008957600102413183639005849742917896140245624185908047340731145592673868597338340707529875238156305746117329163374599275850774978997611435783387468899251601177122176665033204084196530336495088655245955782172979083246101279751053652216175943605657605981640193448356609871933755872520000890451352924720137410948678523117488729725554347493708254840661366911401726694999339565999406519290402462006987475062899342730221307908391047485348774748984200886145993833047797419382033388075076291153074144798621201986685498517744562809405948931400069768512800332749056681234009550389397386726592623513333641387567061845579051398104880803305153703818126337803077692621914035836372012574442456730247984489684635515693115427682153767808281999691213083215060291758902083223936348243553156933577471205439245770861775449800545764783922795917823761290391447914757938723194962501962078370113066998123461114374591684486266682460514360954737323706355628101379930296866265871922720862368006525901337696793495301086390366729405836395790359048614830273152940890263397849914828500633382602821704352743853459595429472210407640099484652334432727827195685391199615840922769055557583574770503425036872319592458922350038081103352983403428301036103301899500530636620079564208092666850582386159013284945967636824126667073471604599892418932394569856705491097742838278247978476610246539371288848753999894290267602270408135928297425888766133353751949017791981105922897340323344631727464729029890767788940225727190072681226715866833685966550041289042265753711274423420853623538685414161091858371977258565043505375663556820650021597467324260484537892758648760553077993824829598444046524343129661816708688879454885374758415913583800690021910568996546066018181024161458323672069953887228982686109005073634359514802100573470111505832772714836421592738260509878201576159274859373445846142451286201379180308935710107830787039231840805435750581729114173882218865318529408646029790462415306406141713351198074188681076841858111702947754007395288429779813060025928039444558354925941802399572310408030872755942417221733967486531932586662470699697378096469379897686348223967617737081131332158833143261922151702957476999196057666805464227544699920685113948710486102662273053059650770590417944340106595733090212849357031648913175941525070822988841719172271036802068116857051812866597312255046399123450047467096654128089303760467925610345649318649911725008880233892985715292425390058584510607216245278801407053489593784507701208202150760572468181500634751076659385367327782262492807991105960763302508185701534607438402384617387181186173588654476330386106245133845924229743282275643432252820937862635823011190216806769575716231541256075859244337600227545610023669286673701389198270873964370422928655643628366861462037270174971720321902934773285131306743461051301871856611369349038784390309250258039031401889903392759948533366024789047895030849111927529117269003609987257111582369560126952413250262103417711715068293272462288486348984127752624547817632731816639326652270249457817163207400365576419466362681725621782450147215401355654817711327602282600140367875226006302554662444474443222152233874177454090825111436788980292830252762561)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4393111670615706698093539061529038657033,7991961705168306560635377165,4393114347893774380114035022566208411150,2447661063330048512720323292452462393105862191322643,8262774666142148477591557662,1372732979489838561753314787516520535555443749035060507623659053,2480469027766967314089891468659669113226186436220469,536106195780292816667783229658469954,28558850972219444088855929193076294,37212347222892514637212996701470864545584712,1051738321682768973370960,38802234160703069720050854289918312078743133,37676230501287583992563007170783680646977124,8478009210553279853588747879,311810407884748741370513237499567616751556400745,567164715056655078543100153860986476,961889959614541830657645,8615847119681389467405227635,23684758059905810418489893410295223799673427572,29856974733472189069246165476152950,20712726763868659383354187762934497438433364631659583098,36711272118320581806446543124420628863620738,35977481770104668449321094406041303607514757,1051739150345117590460039,7965365337064727123680171656,8534839054684247048303482508,1051739150345100408493710,536331471165347983835383558224058000,547040583436076065819227706903074450,1431545395795151340315861588948651347784823077887133896390317722,28558900526089675608296515823441563,1017796322570415821774348220733730021187127873902843548,572681550304903623136531133438465702,92688875904267540759365389476568444577392887232573307604821888743872176,70580908382810644895949970020019,1390409297976702800551468345012914462873931355472511417484154554,4722649634814009722271933780220228703932,2989207147565264664949718650439538203858624,10276085630602449286735341075168599211887876543000276114016111517888332479907035670697268020987785905907177162,359576782283967649014792691971842217676,212686864563100137711684613937781184205,297767842768886324823196557418796848846,8424816769656296485252339407,8478009210553350222332925650,1038482426519775445096149,20712726763868871720217707617002448702115574643616224986,174729762952307766809172572599971478836938728131955062314719,1404068271352912988642862594169968091761118463714546605216601826,11390232969025203239376794367133711933379349288445187227772604487401,20188924577049263777469987118888981603630232054463043308,20057225741506264789907499910172464446460182852278523630,70581019603985004606715928286961,314843537901491039189031646129486709542943201013,1041729107541934894618358,25962752021862366913267822138201850,4736716620163874957330856627724289185532,294817087559744044396636871868980779003093817110,65252272841234244872074148288284,1051739150345126180394784,1431553169151302575690027571114899284953484228738580950013810480,4646863663891627600460940204167673255731,19721992341941900602802448113122073038487053843923310404,36997363477330665144080502691764039,8369173125208409307160057677,68560266232999867395110442211151,21268923138627950267276329494016416511377334763762227028,4646878104967265400450282054610588899158,1390409297976700975280080796147727494075428235003149439266297692,4585639426092480403277681792865,307071221517524085315119916800511416164,20718713074174025600613724063837617251143935530740324202,4677450348870318467740678905837886707564,169747003367720428942357354767622285956051316703093252527985,38437452651101819090262131535742080747640700,11391564116916121504344724588797794255389241722313843553979726927742,38437452651101819090262131823987856773027721,4692071856823952525224060317288225380242,11770787054780295238047349498125424816268768449398297073556,51427927392632151462903688884746760941090327356772858863294369,2604039642003938699532333662371347418313362148071341,578212478032840907416926284342532014,45515787295614278001104196475328432,15543211440872602700695058782893948325558331364453489967055698728100236631265920718775,96083462662540210547960786756901529589815189131720883713347686868359105,2529505155020585054420426091329334014980313973168073,4736724327756878534389210805982197094349,2529505155020585054420426079239484694295360849614803,1611646414137130073208719403328968971098068,307072357332478814770138262654224013269,297762730898504172587145648315885950934,570911811031784087796805531636144089,3169280043742926342063968491483,308768719141067441907237857778243928176910899167,1390409297976702802290931930967558987530683440136929366293714918,28200909086565115734217535392081203962081692333685181143298554217409712857255300661573763307499,317875932826580892651647256735323190876173244401,36997343660617596949369952577787890,317868653633804803570082687012907479300544927735,20718713074174014711577982593806786423120468917138593791]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 468632567955466372735307629338172528588999688656097448994894179238800591177089558970931682461878994074839286046689973005011945102470883946281649056523350474456400224519215700094522847096090728409748410190434055923726794818649411635215995206562157589443353762214538686627621162615296651275771125860666395685506584256295428483429946387659299248149672317273390186946378175776266539364884663627262728940190120374760397986602795432974974793338695669013607120133752252881700202801814953016594562721650517402383004358571503001122907568122529076911333900428033266771569813014297256395079570271576282344639005746389742284850972368541840111071117223454791015997827124591562421721656208530959675795829522958405928909137992094315728654801572189445755830623837813812145080715353901677266552549727098679724471039379387421082601239753590047714092726473091557937928498532731780904617332308649827096429859891959792447707320338881656076577967548514489940775941094668317235824708638673840321625682467891202232768711120194668187948850703387259062935163840259276769406616217694597323202536582769848722675160347157444240675308493203422759564480777227364669539556010826257376391223736592937447840043951527106545726607616564464712430378362010742946942579022706802423904878000837543426522288239682398889952766395809416419074892840592381415493394758020850380297296474654428009476379326110428600512048083016691261582847261439247805625170418864666636881203181520988105703311829249544145569911012951768774653983887846548783423844073107806338291762683941556831856465063277257395610665987998210900893850891659352938109313438031948799136821604745115786351438237258400951146595530584139860862304952103002318949783759708335734809700536794510850030154987640083569125078194544537018645511404422871010667250687824243192640211900343650491978141033927517795315951385077835035574444144603208570900842725246882374692208993794874488940950278747603341798256366395939752768778801364267843430351848916665342777509047030501754645048849792641998942942840871699448389139644777092337988205387368966714391082559595960404714720130194333520925462438266556565368209673507077370625622103141682745694632126952548411991960830596935424412562091277161894376795089143852531101538716611655134489861689807238280597106070942796305273673891332996190860074521969855152581681498866367993622927961879183127904374430094269305539573570030910471638261210171139600490560308364491995913503946529218320123460604000289145039568696689320102677876555864914646606924861197815823723772437791031808904585155000679778141591991716150620851244890616441395400654852426643131128184172415687958584495941203451091816101442738454413187416316115921857091201743128035580484894653527148554801515940166768685040696254067809684855879273502125569366874322717789004091317098666523925116050118400982778880646851778944924762742940130271745225355824291500598417453075673268665811105764418034018706991845185074257194074595977042663115568382459206310293121098092881603644850032727350852651490217338991666013102891242371127950037193968295164137781311435124797955858577894469192710108692133493368947050343430823402409231860124539431116289446635833254151322891246013563122687001772393)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [70581019603985004606720223254530,69699441624735570963333232793681,303082401695424491688854906256226359379,70581019604872646338391249361023,346276549967455585358185401227994863745,13202656456509307524150084165328309862222895285,265862476142300724665532890049432295732,20742921001395237504759464429790983327651046116920347301520519405274035780061480592278498294737424244652582309430347327183280,235593998930455897906828274264788168395504074006633199170228542506686018527785328009940959777364416,178010714678192856932627918897962442925058121094443578822103764177320005496796704342941472333442034304746192200046905104650942496139522870167822506495]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11617495153835763407900105144909270913621842557225435775830241553643275393117202289119054804312310787669139446583906878789701285816355594691633774114769360312784447121991614195920543137696765677296943856625169303208169662137376720829164356301394246777625817263572722450600378949052752531630077601724188154465498471754816880843501456634158778956611544018575112705848303049496210275170000289332899712910348343320248445038311609729203854826992243221026785005824959140668774961022500087249554431082100079063176983579043041484947277580996684589230631050488236112138060556652788309865456715378892903928296808613154983601322273800803964494565976685313219295098960812974744595429300914431066974283436008054164683139716656661414185905951501683395769385898473226177862760890296808823811988458165027564934371885009972093367209021088903816244233235951041777754463892350656350474176193749865656609589687634739054488049183295752904745292004251734652798363167031715061671144321258469813741465598201159481800956164723016400855701127585146116006132061047116866733041004149756046892922179867659508165204876510357982677033587583812586130634595039030381869698154377368633131140243749808757223032821898634193095286914859523997460437405964581452859188681601514114152348631580655315469079771196340793626658441469838293810435460189842289058833714464136890936956736557328999815700463424224568953567010215708186995710611396014453983000532780765114402942262284793597985948483568632755049599727419138905769692758993956573945302158451999075115906244330522511975514499154078482876238699307920570306270808209816915350589998965336557687285011957943020142696909460377867402611092985795533436616563050441119080296265311174386117200639302589066918637965036505563785157759838013722748734281818154542637428016223627117985752493965865662443702311378473848535603824009049176905673368086192070272464188751742782049742965704396701263255308206345356130665862749531330908167332326218411512218900141822925370526476427934814332095930653848730975237514445954667401539359173715807210530927512583987120372671876800324258218411106396550879791081784138354638150214001195197208086120859564635371877067478869971323376689955920646100423927297384669882236449531155818614507247134144439964481700685219569822220784562124200928173647679950476542158885622047513775528934735046684577345370702036957506015972948687620869642031258453318051023231173134891577665625538891339201842548474337550739610696528265341411787913107675509202601235835540813004305941837834827278785151771296679394745503723480795834549229449040954773743677795387846949699144423145373668579896735340884674531122473102125300858173458664834227694710106575027235659190666536850008448191095942223346165452515328890120142584024061964547333975783723386035358962449021048210383073114649830091385901630389373858)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1390409297976704263792569261870477191215516156492006616264186508,309093609473038278591028815951809038633868785454770839839319714716564399219071194490445780348039746168919924515379856,1390409297976704994543387927321936293057932514669545241249421973,343615903852027070285589522295644035737,1547589935262884604973043375950512750834801780676631196,1345615899992978332524649704321539165408533849281548647919622814,39521803747164018419552958935880739260482405001564741180138134112083612086951567799836111064756576277733583901225861812374469196487400,3442493784981093229274480160303637628542444121359066837656777902053815680666337186567789296,51297239833637537665309938975301675619748428414724282624257709647849609935718554378,323762616287288839685854832636041810133814399810386120808083464929855283019229307506957668568719798266009742833740557779130695411975691078,1611657713954298099250878494132023616183112,29856974723800044552443613345651530,36347989610424589072672802137447243,406688911124748702253723512063940663838226069757744829624443419832801948002345019349836,123917962174010104653,323762616287289252936634788398312288486930111299436036622540406785540551599311513634616952424429056986036363039963919189435202846784068525,97861905816441023418004065950689967134934828024642821533168790921865751375190146852979816868397483034489201552606641515610102854610883329447357497305362541419464,97862657978339628841353205126005778901045245602316253728828660053227938959304842483504740831094786280735877345259115473131036234952384180903832217059782796876770,11601207297881035196389788249642974617114702175546877763022557690068680652411027496193697144452312092520858414052550333174123379761858550903655076635514870766,11946097046468558141378639283053571918846830989201170418555109640350015215636671362022286851689592543511179631943178038618669413584986367644480769751066450943]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13884411161726825884894029861834450101816312745697569693747578874211103396465396676919567133836584142139599040760022073817795857873889924468653548920281937441790354013526240200462287938027775983906754086957233547209450882579005632943185772552212449258016269074469579720858332689847672603269579956446922779194863089074569810279314786795966058999245373827609703923903279288684110528914610777042158798977280008280073586009360558529789081782243006768110297116859224426386138605966530104021666381963391174763826430453330465694899706756480927803706641881419968353167532506944455494685434443571577151679319068536606016633921457860956558735079137470959972863213594357100466037722260631932558296808685857475861613202155982200929470013170900808193210340047266855026632031332679236321224809804248347384155933544483913591264768186970210374154927382548337459418590193159315671327556951224437702088755386814075815969693739899122340354707310061864005448172490029705815232658722420221168963015802237954916114397222627981623553596202958848210982207985754577144677803954428008973489317122670429279194941241891507029142306806397906908128098228333775785043392506748892405345423979063084543271135682915797272811954534541834130528704522259034109990574274120331496148332912272148718696336186855551776785024783441891455668440293454478551378838564007345150328069522139011671334924829198672703328886612746151287172216414701186233561081691319619519714755532554291322748199413588925460519468704472648686605661456475750478258992243323234664042004766886451783624406327760321566098984469729910963108110145613581975003031033038629619303524607847302954202432370336646866224863043433042187324228952626024192866904502365734463930535479828262069741406008933961748164383361802781942552564754619068912117948176019322203000893610912120794049948631615604577471140808855621889967515492709351702548280362503164189111500676512663908569648156251548562699880380416669355234488230996464278634161713436043985390134740380954840066865548290369464912019474640381888324909672527603748510118683762109381444062133989772186323863679522371530188675220041840828395505312051124976757169489276837578094004273804106536825931251901365578793901577755383388133763921396674758825941843210390806563683282280946109803142189505363481588841300254460636375261975208151709592435778718877012897330963518992686694449818263543250692928982152900843041885283982413513619143669075621484456978896855496652203189158214278205180302253024123503933862049712877563867084489676692705506004032154420903536472265710888251332242674574317089308783859298915427056585112476366382975516238699395603566782109167506375203087572018714501156396536355703304971544046911999625804932540200304697241066344771030588819823010703000401931863308378652207235884292949579875454111893722835252041809589693146749801)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2836760638908837119493196089317221006220365,9501211930951250987515362522512777601813847525,37731153500126742624913576419769627746077874631680540799069924429402555718985526588490486105520994590805442272752,11391568535995743215837186909037699673238273170577353621312026811903]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 43285624363676828894099198487676328401709340507048658512634784514924851789572721228241094704275914412723168289333452048658723303105244688088317771038939939676880914761539687480290685221813866616034018306900716240326549763797468025487180778772785664794197351432493558801178575977499910504510488008693739837613433884329941417046808727850859859071344801693378396513125434349092544845286987689887180598801184469028345346608361335156843814455255033024374009078482822476942550302788918686502047503565573916734680835645415002487549004077630400885690694482993043763890071307219603590402950966980151083792541294220290340654588881371021577328895299945418047737507217898378195332271192581673383996677802667212162685494437562250841636972275020963993364829470162138029056339914802738742724248302635061385481535555573113776813853718880748729069524450422007633816065389573910505701663145918261783827572363274152834997745701557041334988989353531577508746207977973376057122002215311601181301753003462030346944400868341639043974123006732244902332228966800001420022182410763784255046964564586998835440842934133125512245353180818944261371495454731135370862498255553574523342675908377187541227058802562459563092476533409011243026941951990106204785257997075145518357700647096153344785884699794127216742235517454555961350009435958187621771751165526670892422409570364785567780991195940637949585430794269992071234528488944712155535386117595931402655642522308641353209459000483821726766691896616708061738629756345311452823577508197190912300317054121683801943353346953743871458751903008403969919423046238581292469487673485858687202919038440455715216312075361389650584538679301691438777663278162756273927825965198173039461740862009242899424922465702836412128032376368453403135379642311837255205666395654034531436170869409390303093688238959332905519860697456223255145587223273552609656047725365892862291091101798383846639758134821244197392800339407507679235554840368865012669112595980969234022634037769191349501853140419516477371980339577490131931332110644762393637911918572900386481124247215815448346800616769246938835361114713634524363155806823759153947680370516430143979603358357160402011455585362326453628495124903771994335378090763429942132978238686450733658440809676125605788114592985359747988808595246537648899843713971175632420611692872523191122126758739574835853079499974294526407390411258158530410669529771254062401325642017226754480960999651556780513229176446264567591896325226521387490061331340653287659110383616251373096366313547679406441721024916711719850258827470006011832901688593841451105044775051445123577434976548851645434361123101790996346671197097382491819883619371858965702440514323865179226710984785729184905484480535539158867433890035374351845412559270756447962737)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1390409297976704263747967771473415944932444719946709893252226560,4480842665448833096265551026443664858626,65442650848543003074790019931655,90882700991562219036946592646593858329037246029339959868077294185717263,291119349327285688964126331932235636254,8615833542823565050775150154,123125231877737225827,167569943785380683807777684023012760687920379435114133823089,169747530163062601760433136003386813502784918103412128718455,24015403003335005581428613681815163,69907498015659915682935819312768,69235817621356081910089396625028,70580937397474190655024633323146,70580937397621764607614309736082,36348603640773332817431042313723539,7879800040531506121725288086,7879800040531506121725288094,896850608443695929128873394165444368976815542605338932625924595363,6277775268789827752352924980403075008558012004361854000814,8507037007568299095548763823,300739714525800978816941963495115880513386159793,169727697506921461006668304627705145832773066272816907787970,1017796322570415821774185911929627829851608266529939139,25962752021862662169265993644678871,4391782523769368449924198087377937342170,70581019603985004606722370739935,51297048954964720008323398773075038764570822965980030104557503756867048329506299617,21332282148376205239172555490542454286806323231849848551,65252272841234244744532410277609,6686593394374319107856340343258615286546554448590139495991411263971053,8775374682617958758640916492353787744670390299924638821754640670919934291799812398090658435299889801524399125089591182,300704261058283284528558941233660255123307339665,432720082850588401244369463474703037233263913680685451995668445633439698972486488137666,1050771011361518720476738212286126511795585468872597060386201319162415745879290276680938705353467495919574193381320,4824995939208745744100324637594142168916911873248965887435150560583403045106229767086126098273743025784215315004300740249759358964,20179921359714769599704880307248487933729856826462281717,285804709538513829893120804917376131062,11390232969025149342117628682345795279863245659456021006149298003959,97862580883242697240059352091278107870351835720391028532327162004485817750450964343640935277622989689618800318839892412019034736995083152810435373829534104264703]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2195228146749422469218271677886566674722141713789321311537268795596919956111713875375197792421112948097023171251613951683238626980428612985432652345783931207613880344760712195649760711380810670571247843335349909107166212353703462140117018691564433750156496250445028848350625248470456722252233985766363810959531864615702576593641040741809184872231857852580880020310528706700908469872322498544890033129960060765043604788756298163959365373681717311524113190691959710118621318912408341136151478239402543999555332778007613972240675922982617446532715094531981493880119302639565561220186910963827197307916038989200319046684837898433801677914649782653108408260812815967871149861835286932005383997570065492058926383658118905128973914342079079850120034067011714009446138626191632461010072917081879272980817511562130532287069786585984005723814313173081827913129136402029561436556898883747035924996044695174757551192912834750160119780969029179147063621628303076105760923345581365040990208021925651796844180665648456685323856957102327008241776366692553907403443886851754594751813322798936937328600022417936663841522969883716573472388780270608756849343177499466004855332305587005291695715127023732536389687682959501197779969135098189012945110108705414023929844337405947712541062116609707564408691869595595077911824509062829112216596977678195837456769277742436423531990108573469999387655120151899593147517171963794747713087608368555975423008646038926412182383057264838155247751961165888038440403307833032315621179900406720885809439809057278185481357661748518044308041634559153565383647545812887968925886792583086802895629784745127073712515702335023644083194272860327617559488548609442789042243740286535411893591423606032935679052272999526685015907518042800168957212748420977597947557332342078247744620076229964852917682329817304820201764743686968237291497057462987778267518875628140542697102334072248152535187286667975684580270913594283164459446364617664929752115641328623404381431974145992266783410571324260294070540251702503774936362783888428427143248697191774343548857294877808177173807176594574469660922178520857267695184102328276062960140862092697283901051312743731257765874867784653481906136873034781191677370764088653852056206241061907472837225261715060000762597220272943943423154560383045031756605058639610019444114519246202403423976716518495756902414384830080165406635964756871683167415697442232617857618888623241841636788584453743610394297002057538635714174393142341543903864442146947719448746786483119462602246135433733663819178350414003619918620729620434694643841516219386765662751447964595429597958049912861282663880823128679961122754809259708344353496204005518230220018699739467797223275355386017834975894065804141417259528558725761967280956771708597392404453031856296743793529463682478010177289929010666287179754762220698630509443265401322101811622840526615829680734316567581297361991264329028059167825484294824590427510824409976107062491659063247960134351071968195275025268149749772520393016852)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [127005341597066535220672613898528497521467423445393906970835383540664448149352652990825574656110333768329437336,578198365717096877491844785788264601,8615837084598515163938791578,37212286064288032692953225855205248040280221,304842078314466085972444143908111385219104350375,550772536892373956402549238198804649,129097012334849480386294767977372055454816725096554526719275424351912463310272575349564994463316324640067002542,92132864851464537567327490461101789066744711287246316353447204176896236,36348613619248818948144110744543469,300738741192617592160517623338928032891699044592,29856964829951874786206165306417400,588906808039405013544253418285114058088490922616186578923856013288091014401448792892854116306859998464263819321296655938068738,1060869473037234960755548880851486246708790842692607492787025898134993501632408588902755789734877362503901702627590,8523184196511103311256813618661729220180927868767159052480877855530166986542828770001152146394597113072861943831830791,130748331338362331874654558839834705726336737631572287011459076331736906862552493160826468713164269856902717708,1057562725076209914086324883750091975613108993107501287414600727390965466615741283509705504848494604672789827920141,8523184196511098831767796542816456870643019281582307082176613218588839233489616980111304281340994505502380169990611214,1404068271355907241415787503038414033271217608364671664360890639,65756898762549149163037817194609545886922327006794730164278217998937632774938534552228965190183067726619585865892566769936,8664553383749383722326398234965207572841920844523806289645879294067775741671648204435243151903548817651487981963419921,191421813670335937805101588467052716307,66674807898900354982125683787877048289194227473859792960625610147749366234670490718671788607293294097647622433776653672727,729934085999474775970036165505357319743734093980764691159192424747001553208,11390232969025149356367314378486243225851358737026932842797214048580,2529505155020585054420426079239484694295360849617344,2532094849404521618027394878331769853018532609452515225922538221781752511256198647386631493380451891381234357073260683758,2529505155020585054420426079239484694295360849617393,38389373962020846013771927241974591310677881641073119545680008482784325628365045318369920995450393349596756346097005394224315352850935,11390232969025149356367314378486243225851358737026932842797214048760,1807223922240498258519703037895054488088191668658171754948851932171393008403561587359532473003748205055]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 56684386415287783560958441426234216685411566334657087616023023093526973252584826579322631216563822989021171608376712879501277768117478998513682998151061457168833883328210184496104160722635529123499850859297989194870181919642724906260247213377496800160736781810380625347521452418079465836120918887130268614082433158219924935250573523629804688076147786336618834883548552077594180516726949717653457746835490684243208549168418024862892422590658430274508331795770250904431541831250903538210453626243343895024137370374972436980723476276946614850246091043304850812506547295504963931488857125467551888178286163378622435727820165720881812729849646114036521764452494914045365872537653207939359108027324405459370881815282283260100738831273146114401004490436498875945988637972841220891351202080781079564460412045741038415823416389082503939952263925147419853404219790162458715752629667704861008045418705534129757685074302138052809596404184437343621585010554196242382693623154426990084489131038114843545596027928323003774261827253974299310175600800658711282488505109879322279351001437569266286162969553324067859076495597199755739139216770293902446721743352017949624703028651540089112982916960484002976774457065517035896516792293300764711099030038374168966643269004347820700834190949339505813781483877112591087881291766341973678494369222306379865386609132449978237376149317849247882770364483951754652544417563325228483282321732485272502921170666842144286355853586024149881842914476342898805653040976455178722219220872314546080940134530051712899265289613326198334043805071591061358270793805653831075281984610000573070897290420286058033609190220875348405368978847668985161234638011225124158282649248654658881969441705302642670234992053417614926765139833522135410665100084513723408874549784708454557579320506591905148414931251116701382990168736832229314442286634304871983501365389592545213342836475687464569684760170798552454289598450222305334014514763746940760964423570233798796990455404758415227757203090678869161159311456714100519571196155290186413528859412128704948463485284925171458564531049178572646344146185060596252069581148051740217352203100849933500599318015132608454105943884181315789239660804702200862026023288369116723878997549155484064684958540018568936703734480752974046088973296329405705700865576112658513988859036057735719515445395111324135688896349312871542045240061938919158803217100342016557094111315280916417158917404761710579714953796610053373957503812629923368017238438942952788464754731474963606473897516027846384524748706336656863932254267725472501357526797172442057682566751548649033634446668488336923158275887715259086394321417556110917758590864064250080307905048472733820924654859366717324882664637789808079681807278797830737403004086388474522955070559715466183270136372748665788266397829392796781192739042457082358889224242034426218085764788265260233983385153717114191456571069814506046059679040215697523647270318536248913414411148051435727499985442270)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [562238000335140744881240453333405406160745523569269776666753717900456889171115233283038473447791285871607]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 504 s9 8704 (Replay.Compact.unpack 504 8704 289134159846527413273534278313476291640112356880715518042707697955851628409822089823168282463960820192908817977257737594380862645578565651626285641729146015575189859912581647686727760536871120411200695284011867589088757999123013389393580319477047336542070636378712642518887511122769767359673964708090556556729470575302405424979549596060246988431723951108372904053039566105951031389749190703679206143804772294964986211724148057096789922752170339955644096836384212728431279290476356281995645251204257954505478819259182353737201529061895288902578076175163267714896891363571989082220684780449643845181097979349520813192189684768286070030373166910472289515028766210230965732622209360999340871812543488109427128136412766404712678774193407800185921152428690369424648820152229955963186344988905167705546243308915131103854912796721200592740272134172663936773906948348963014625755194318159749725863153418716211460418105696005233337584249637885078346613953337155876045209862007163811218455574379115704787216498888656935759743929088414044754963822057097417719612261361363174728419666083057809466910236610210163456713677620623349328691941791085949844928629129430302401026657755281583665719388335977590992198947166804524695871084311504587879407063773410261420578334957413642031140330093969775203342726957825786975783939887859479514832655092972286533675523042729035162861093566723768407310938233236924820398632266306248531558510838221019353418681599614477958996183410011447208577673713228808285174955117972605680764882158000944425803580937814059340252740420384754035872003969412440200393228171309862193225657702396730289097433220392546431077239060278137684813594166604888876591838643068730213329990856740238393005238456797829758488886271329529318146201225912669876024435439540382637444691385744455798454599169243767456932588418285205292626252609803466177389908469622436007912041158090184312146659781325700537823063980446415859726590548386030265778095090753642420311245519429607303893220220413825442167675577262949778292515218743862054281964709433395643412518244185930919924458551722599907599593205255790524343904305201177543621126078627635324389078937715638780190659428446008643056003763967333595411443667225486471600430080776888087511959666690916460691879841827052189411066166208975774123987328974704666673723853226065085954217409108904818188186238284957364780261158021969026950158843984508598046103210389132577609518679368894886220865805517825927147643340430387176361663198297482220871866025175977958912208232438171418612645677793577239772197712689224373326924425918481432559633575936910278050402288359104754004567931391526499817720157930517901073533682939912458914561811239588869382467783455262894193612713213150173734042515865743216501646673337350641819969834653582332425843382732645312116605326464153144233818965273258794831524158977804318575920659079111478432388526164032598739011522388)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496748015154069630053336648822897279618293112445665928 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 9207
  rw [show get s10 9207 = 3618503004345730155203496748015154069630053336648822897279618293112445665928 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496748015154069630053336648822897279618293112445665928)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b8 : f 8 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496748015154069630053336648822897279618293112445665928 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496748015154069630053336648822897279618293112445665928 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=16 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=99 ∨ z.val=103 ∨ z.val=121 ∨ z.val=123 ∨ z.val=131 ∨ z.val=141 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=160 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b8,b12,b13,b20,b22,b23,b26,b49,b51,b60,b61,b65,b70,b72,b76,b77,b78,b80,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
    exact eq.mpr (j11.mpr trivial)
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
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
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  have b70 : plus l z d 70 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b8 b12 b13 b20 b22 b23 b26 b49 b51 b60 b61 b65 b70 b72 b76 b77 b78 b80 b86 b90 b102 b113 b125
