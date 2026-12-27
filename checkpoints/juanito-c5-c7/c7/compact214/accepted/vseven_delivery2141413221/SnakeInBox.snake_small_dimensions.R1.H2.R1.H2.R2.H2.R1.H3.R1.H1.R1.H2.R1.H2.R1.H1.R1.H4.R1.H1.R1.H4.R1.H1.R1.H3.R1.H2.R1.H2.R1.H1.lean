import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 132503030849709)) (leaf 41743278143)) (.fork (.fork (leaf 4563499) (leaf 1257824460501553204927940493436)) (leaf 53330676293661))) (.fork (.fork (.fork (leaf 4276565) (leaf 812149115899509319876720771140)) (leaf 456932729593)) (.fork (leaf 56302275) (leaf 96211495673899)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 138005152948451)) (leaf 52883652708)) (.fork (leaf 54712833) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4424193) (leaf 1049843277800703140339202981928)) (leaf 473577759523)) (.fork (leaf 57645927) (leaf 119311307448473))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 136904835670185)) (leaf 46843117578)) (.fork (leaf 53959077) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4407763) (leaf 911196409186092210184163819568)) (leaf 464852542219)) (.fork (leaf 56892171) (leaf 101716973625397)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 141304358969585)) (leaf 444985893593)) (.fork (leaf 55630449) (leaf 69827243532351))) (.fork (.fork (.fork (leaf 4473241) (leaf 1153833264669805403740172337234)) (leaf 35736342732817)) (.fork (leaf 58384685) (leaf 124808194449539))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 134702322065461)) (leaf 43085619283)) (.fork (leaf 5218911) (leaf 53332555800661))) (.fork (.fork (.fork (leaf 4342113) (leaf 841863304062557165278745624596)) (leaf 461496689413)) (.fork (leaf 56531679) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 139105067229307)) (leaf 435992208065)) (.fork (leaf 55073325) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4440573) (leaf 1129071441495703231432567619656)) (leaf 476799378221)) (.fork (leaf 58039191) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 137997098901595)) (leaf 50064736314)) (.fork (leaf 54352341) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424137) (leaf 990414902064898750246514917392)) (leaf 467805692693)) (.fork (leaf 57252663) (leaf 112707257475149)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 737863646672391243276268879882)) (leaf 452368769771)) (.fork (leaf 55974555) (leaf 87421577420827))) (.fork (.fork (.fork (leaf 4506025) (leaf 1228109365533442170262822191216)) (leaf 37933755179011)) (.fork (leaf 58399683) (leaf 128108474212521))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 133605897822307)) (leaf 42682916941)) (.fork (leaf 5014111) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4309291) (leaf 836910939368709852820780105746)) (leaf 460020114175)) (.fork (leaf 56367819) (leaf 97318390046765)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 139104664461493)) (leaf 54225993848)) (.fork (leaf 54893079) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4440501) (leaf 1074605100974805312646807699506)) (leaf 475188568873)) (.fork (leaf 57842559) (leaf 121509793849421))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 136905372803273)) (leaf 48453926946)) (.fork (leaf 54155709) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4424089) (leaf 945862961526514563876414799934)) (leaf 466329117457)) (.fork (leaf 57072417) (leaf 103915728511021)))) (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 698225385127853240133640929290)) (leaf 448207512287)) (.fork (leaf 55810695) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4489713) (leaf 1178595087991454503742496538716)) (leaf 35737953542185)) (.fork (leaf 58384737) (leaf 125908377247941))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 136901614280857)) (leaf 44562194537)) (.fork (leaf 53598585) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4407683) (leaf 871577492225609516479488327712)) (leaf 464315605771)) (.fork (leaf 56711925) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 140204578791547)) (leaf 440690401997)) (.fork (leaf 55450203) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4456945) (leaf 1138976170883411369896696709196)) (leaf 7147429601283)) (.fork (leaf 58383297) (leaf 124806046703747))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138004616012003)) (leaf 51809779796)) (.fork (leaf 54532587) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424165) (leaf 1010224360840251973481186525208)) (leaf 470893077275)) (.fork (leaf 57449295) (leaf 114912724066449)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 792339658304644127970357018656)) (leaf 455456154355)) (.fork (leaf 56138415) (leaf 88521357615247))) (.fork (.fork (.fork (leaf 4522489) (leaf 1247920940039696207939779362936)) (leaf 48934106603603)) (.fork (leaf 39058595863) (leaf 130303738617901))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 132505178579145)) (leaf 42280214599)) (.fork (leaf 4972718) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4292893) (leaf 827006209981051255601953849358)) (leaf 457201197817)) (.fork (leaf 56335047) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 139100905971885)) (leaf 53689057392)) (.fork (leaf 54860307) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4440451) (leaf 1059748007188411278803332268172)) (leaf 473846227747)) (.fork (leaf 57809787) (leaf 119311441764563))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 136904835899593)) (leaf 47380054034)) (.fork (leaf 54122937) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4407799) (leaf 935920755438411884356153589818)) (leaf 466060649233)) (.fork (leaf 56924943) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 668530540958600925356459376646)) (leaf 445254361817)) (.fork (leaf 55777923) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4473337) (leaf 1158785629363639204299945443412)) (leaf 35737416605737)) (.fork (leaf 58384719) (leaf 125906229502117))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 134702591025205)) (leaf 43488321625)) (.fork (leaf 53205321) (leaf 56628540153895))) (.fork (.fork (.fork (leaf 4358523) (leaf 851768033450251791294590943256)) (leaf 461765157637)) (.fork (leaf 56679153) (leaf 99516876496949)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 140203907735727)) (leaf 437603017411)) (.fork (leaf 55417431) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4456857) (leaf 1138976170883397857448144502860)) (leaf 478275953455)) (.fork (leaf 58203051) (leaf 124805644050563))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 137997233135739)) (leaf 51004375112)) (.fork (leaf 54499815) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4424149) (leaf 1010224359954776731096469012504)) (leaf 470624609051)) (.fork (leaf 57285435) (leaf 113810124972175)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 767577834835439091427274178582)) (leaf 452637237995)) (.fork (leaf 56007327) (leaf 87421577519247))) (.fork (.fork (.fork (leaf 4522393) (leaf 1228113899115955198962762645616)) (leaf 40134925950981)) (.fork (leaf 38521659407) (leaf 129207851573347))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 133606032564323)) (leaf 42817151055)) (.fork (leaf 5021876) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4334095) (leaf 841863303177095435342177665044)) (leaf 460288582399)) (.fork (leaf 56498907) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 139105066262651)) (leaf 54628696190)) (.fork (leaf 55040553) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4440533) (leaf 1084492905179650891422031331382)) (leaf 475457037097)) (.fork (leaf 58006419) (leaf 122609976598687))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 136905641074869)) (leaf 49259331630)) (.fork (leaf 54319569) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4424117) (leaf 990405230067978467210733617168)) (leaf 467537224469)) (.fork (leaf 57105189) (leaf 112706183602251)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 713101823203087120943374598160)) (leaf 451026428647)) (.fork (leaf 55941783) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4497955) (leaf 1198399711211152762293703704676)) (leaf 35738221977645)) (.fork (leaf 58384765) (leaf 125909316690019))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 136903762026649)) (leaf 45501833335)) (.fork (leaf 53778831) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4407735) (leaf 911196409186092209084383756336)) (leaf 464584073995)) (.fork (leaf 56859399) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 140204713140347)) (leaf 443643552467)) (.fork (leaf 55597677) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4465183) (leaf 1138976170883411369896697168012)) (leaf 22541129293829)) (.fork (leaf 58384669) (leaf 124807791796355))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 138005018599603)) (leaf 52212482138)) (.fork (leaf 54680061) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4424177) (leaf 1044890913106887354177939357734)) (leaf 472235418401)) (.fork (leaf 57613155) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 792339658304644129070137147424)) (leaf 455724622579)) (.fork (leaf 56171187) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4538769) (leaf 1247920940039705221737177612408)) (leaf 51132995575837)) (.fork (leaf 40132468775) (leaf 130307497500845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 132505178579089)) (leaf 41877512257)) (.fork (.fork (leaf 4972590) (leaf 1267728283084220669928156954752)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4292891) (leaf 822024830477183337389646970892)) (leaf 457066963705)) (.fork (leaf 56318661) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 138005287166179)) (leaf 53286355050)) (.fork (leaf 54843921) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4432411) (leaf 1049843277800734667185862017064)) (leaf 473711993635)) (.fork (leaf 57662313) (leaf 119311441764505))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 136904835801289)) (leaf 47245819920)) (.fork (leaf 53975463) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4407779) (leaf 911196409186092210184164016176)) (leaf 465926415121)) (.fork (leaf 56908557) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 653673446877058986333161201670)) (leaf 445120127705)) (.fork (leaf 55761537) (leaf 69827243663423))) (.fork (.fork (.fork (leaf 4473257) (leaf 1158785629216065251710269030484)) (leaf 35737416605713)) (.fork (leaf 58384705) (leaf 124808731320451))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 134702322327605)) (leaf 43219853397)) (.fork (leaf 52822711) (leaf 53332690051105))) (.fork (.fork (.fork (leaf 4358465) (leaf 841863304062557166928214392852)) (leaf 461630923525)) (.fork (leaf 56548065) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 140200551833759)) (leaf 437468783299)) (.fork (leaf 55401045) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456849) (leaf 1129071441495734758279226654792)) (leaf 476933612333)) (.fork (leaf 58186665) (leaf 124802288115811))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 137997233119323)) (leaf 50601672770)) (.fork (leaf 54483429) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424141) (leaf 1010214688548219814063071363096)) (leaf 470490374939)) (.fork (leaf 57269049) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 742796666782183246296282071052)) (leaf 452503003883)) (.fork (leaf 55990941) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4506057) (leaf 1228113899115946189564484649072)) (leaf 40133315338245)) (.fork (leaf 38118957065) (leaf 129207851311203))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 133605898084451)) (leaf 42686259806)) (.fork (leaf 5021748) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4325659) (leaf 836910939368709853920291733522)) (leaf 460154348287)) (.fork (leaf 56482521) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 139104933028021)) (leaf 54494462076)) (.fork (leaf 55024167) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440525) (leaf 1079557465668652625655670014100)) (leaf 475322802985)) (.fork (leaf 57990033) (leaf 121510062301261))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 136905372803301)) (leaf 48856629288)) (.fork (leaf 54303183) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4424105) (leaf 955748349207967563039883952259)) (leaf 467402990357)) (.fork (leaf 57088803) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 703197093815532109814848192524)) (leaf 450892194535)) (.fork (leaf 55827081) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4489723) (leaf 1193447346517305449837751713954)) (leaf 35737953558581)) (.fork (leaf 58384753) (leaf 125909316427875))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 136903761928345)) (leaf 45099130993)) (.fork (leaf 53762445) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4407727) (leaf 871577492225609516479488393248)) (leaf 464449839883)) (.fork (leaf 56728311) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 140204578857083)) (leaf 443509318355)) (.fork (leaf 55581291) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456951) (leaf 1138976170883411369896697167948)) (leaf 11545476112387)) (.fork (leaf 58384657) (leaf 124806583574659))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 138004750229731)) (leaf 51944013910)) (.fork (leaf 54663675) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4424169) (leaf 1010224360840251973481320742936)) (leaf 472101184289)) (.fork (leaf 57465681) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 792339658304644129070137081888)) (leaf 455590388467)) (.fork (leaf 56154801) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4530727) (leaf 1247920940039705221736103870584)) (leaf 51129505521691)) (.fork (leaf 39729766433) (leaf 130304007577645))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 132507057627309)) (leaf 42414448713)) (.fork (leaf 5014110) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4301323) (leaf 827006209981051255601953849414)) (leaf 457335431929)) (.fork (leaf 56351433) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 139104127393965)) (leaf 53823291506)) (.fork (leaf 54876693) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440493) (leaf 1064700371882249584611865968782)) (leaf 473980461859)) (.fork (leaf 57826173) (leaf 120407194820635))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 136905372803241)) (leaf 48051224604)) (.fork (leaf 54139323) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4424081) (leaf 940910596906454227163330347068)) (leaf 466194883345)) (.fork (leaf 57056031) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 673482905652448238364382052364)) (leaf 448073278175)) (.fork (leaf 55794309) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4489617) (leaf 1158785629363652716748094996564)) (leaf 35737416622125)) (.fork (leaf 58384725) (leaf 125907840344261))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 134705544077493)) (leaf 43756789853)) (.fork (leaf 53582199) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4366867) (leaf 861672762837928402911926779932)) (leaf 463107498759)) (.fork (leaf 56695539) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 140204577906811)) (leaf 440556167885)) (.fork (leaf 55433817) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4456871) (leaf 1138976170883411369896294056012)) (leaf 478410187567)) (.fork (leaf 58219437) (leaf 124805778268291))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 138004481728715)) (leaf 51407077454)) (.fork (leaf 54516201) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4424157) (leaf 1010224360840220446634527490072)) (leaf 470758843163)) (.fork (leaf 57432909) (leaf 114912724033613)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 787387293610796814962434359326)) (leaf 452771472107)) (.fork (leaf 56122029) (leaf 88521357598865))) (.fork (.fork (.fork (leaf 4522419) (leaf 1242968575345848894931856703606)) (leaf 48933703852041)) (.fork (leaf 38655893521) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 133606435217507)) (leaf 42951385169)) (.fork (leaf 5218380) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4342043) (leaf 841863304062539150880236142612)) (leaf 461362455301)) (.fork (leaf 56515293) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 139105067163771)) (leaf 434381398715)) (.fork (leaf 55056939) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440541) (leaf 1119166712108022117865006071876)) (leaf 476665144109)) (.fork (leaf 58022805) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 20 41 5 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 136905641205941)) (leaf 49796268086)) (.fork (leaf 54335955) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4424133) (leaf 990414901474535384244131266576)) (leaf 467671458581)) (.fork (leaf 57236277) (leaf 112706183635021)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 732911281978543932467369525284)) (leaf 451160662759)) (.fork (leaf 55958169) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4505987) (leaf 1208304440598833875861399470184)) (leaf 35738356211759)) (.fork (leaf 58384767) (leaf 127008827564131))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 136903762043033)) (leaf 46574649350)) (.fork (leaf 53942691) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4407759) (leaf 911196409186092210183895384112)) (leaf 464718308107)) (.fork (leaf 56875785) (leaf 101716973494325)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 141304224751857)) (leaf 443777786579)) (.fork (leaf 55614063) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4473219) (leaf 1143923699357457876775989264462)) (leaf 29140078338053)) (.fork (leaf 58384681) (leaf 124807926014083))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 138005018599635)) (leaf 52615184480)) (.fork (leaf 54696447) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4424185) (leaf 1049828770395719859609753681960)) (leaf 472369652513)) (.fork (leaf 57629541) (leaf 118208171548823)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 792339658304644129070137147440)) (leaf 455858856691)) (.fork (leaf 56187573) (leaf 96211495673871))) (.fork (.fork (.fork (leaf 4555249) (leaf 1252872095844639916863203786938)) (leaf 53330676293649)) (.fork (leaf 41206341687) (leaf 132503030833297))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 132503030849709)) (leaf 41743278143)) (.fork (.fork (leaf 4563499) (leaf 1257824460501553204927940493436)) (leaf 53330676293661))) (.fork (.fork (.fork (leaf 4276565) (leaf 812149115899509319876720771140)) (leaf 456932729593)) (.fork (leaf 56302275) (leaf 96211495673899)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 138005152948451)) (leaf 52883652708)) (.fork (leaf 54712833) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4424193) (leaf 1049843277800703140339202981928)) (leaf 473577759523)) (.fork (leaf 57645927) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 136904835670185)) (leaf 46843117578)) (.fork (leaf 53959077) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4407763) (leaf 911196409186092210184163819568)) (leaf 464852542219)) (.fork (leaf 56892171) (leaf 101716973625397)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 141304358969585)) (leaf 444985893593)) (.fork (leaf 55630449) (leaf 69827243532351))) (.fork (.fork (.fork (leaf 4473241) (leaf 1153833264669805403740172337234)) (leaf 35736342732817)) (.fork (leaf 58384685) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 134702322065461)) (leaf 43085619283)) (.fork (leaf 5218911) (leaf 53332555800661))) (.fork (.fork (.fork (leaf 4342113) (leaf 841863304062557165278745624596)) (leaf 461496689413)) (.fork (leaf 56531679) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 139105067229307)) (leaf 435992208065)) (.fork (leaf 55073325) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4440573) (leaf 1129071441495703231432567619656)) (leaf 476799378221)) (.fork (leaf 58039191) (leaf 124801751244899))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 137997098901595)) (leaf 50064736314)) (.fork (leaf 54352341) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424137) (leaf 990414902064898750246514917392)) (leaf 467805692693)) (.fork (leaf 57252663) (leaf 112707257475149)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 737863646672391243276268879882)) (leaf 452368769771)) (.fork (leaf 55974555) (leaf 87421577420827))) (.fork (.fork (.fork (leaf 4506025) (leaf 1228109365533442170262822191216)) (leaf 37933755179011)) (.fork (leaf 58399683) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 133605897822307)) (leaf 42682916941)) (.fork (leaf 5014111) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4309291) (leaf 836910939368709852820780105746)) (leaf 460020114175)) (.fork (leaf 56367819) (leaf 97318390046765)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 139104664461493)) (leaf 54225993848)) (.fork (leaf 54893079) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4440501) (leaf 1074605100974805312646807699506)) (leaf 475188568873)) (.fork (leaf 57842559) (leaf 121509793849421))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 136905372803273)) (leaf 48453926946)) (.fork (leaf 54155709) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4424089) (leaf 945862961526514563876414799934)) (leaf 466329117457)) (.fork (leaf 57072417) (leaf 103915728511021)))) (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 698225385127853240133640929290)) (leaf 448207512287)) (.fork (leaf 55810695) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4489713) (leaf 1178595087991454503742496538716)) (leaf 35737953542185)) (.fork (leaf 58384737) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 136901614280857)) (leaf 44562194537)) (.fork (leaf 53598585) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4407683) (leaf 871577492225609516479488327712)) (leaf 464315605771)) (.fork (leaf 56711925) (leaf 99517815234611)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 140204578791547)) (leaf 440690401997)) (.fork (leaf 55450203) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4456945) (leaf 1138976170883411369896696709196)) (leaf 7147429601283)) (.fork (leaf 58383297) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138004616012003)) (leaf 51809779796)) (.fork (leaf 54532587) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424165) (leaf 1010224360840251973481186525208)) (leaf 470893077275)) (.fork (leaf 57449295) (leaf 114912724066449)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 792339658304644127970357018656)) (leaf 455456154355)) (.fork (leaf 56138415) (leaf 88521357615247))) (.fork (.fork (.fork (leaf 4522489) (leaf 1247920940039696207939779362936)) (leaf 48934106603603)) (.fork (leaf 39058595863) (leaf 130303738617901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 132505178579145)) (leaf 42280214599)) (.fork (leaf 4972718) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4292893) (leaf 827006209981051255601953849358)) (leaf 457201197817)) (.fork (leaf 56335047) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 139100905971885)) (leaf 53689057392)) (.fork (leaf 54860307) (leaf 68725718556701))) (.fork (.fork (.fork (leaf 4440451) (leaf 1059748007188411278803332268172)) (leaf 473846227747)) (.fork (leaf 57809787) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 136904835899593)) (leaf 47380054034)) (.fork (leaf 54122937) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4407799) (leaf 935920755438411884356153589818)) (leaf 466060649233)) (.fork (leaf 56924943) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 668530540958600925356459376646)) (leaf 445254361817)) (.fork (leaf 55777923) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4473337) (leaf 1158785629363639204299945443412)) (leaf 35737416605737)) (.fork (leaf 58384719) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 134702591025205)) (leaf 43488321625)) (.fork (leaf 53205321) (leaf 56628540153895))) (.fork (.fork (.fork (leaf 4358523) (leaf 851768033450251791294590943256)) (leaf 461765157637)) (.fork (leaf 56679153) (leaf 99516876496949)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 140203907735727)) (leaf 437603017411)) (.fork (leaf 55417431) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4456857) (leaf 1138976170883397857448144502860)) (leaf 478275953455)) (.fork (leaf 58203051) (leaf 124805644050563))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 137997233135739)) (leaf 51004375112)) (.fork (leaf 54499815) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4424149) (leaf 1010224359954776731096469012504)) (leaf 470624609051)) (.fork (leaf 57285435) (leaf 113810124972175)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 767577834835439091427274178582)) (leaf 452637237995)) (.fork (leaf 56007327) (leaf 87421577519247))) (.fork (.fork (.fork (leaf 4522393) (leaf 1228113899115955198962762645616)) (leaf 40134925950981)) (.fork (leaf 38521659407) (leaf 129207851573347))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 133606032564323)) (leaf 42817151055)) (.fork (leaf 5021876) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4334095) (leaf 841863303177095435342177665044)) (leaf 460288582399)) (.fork (leaf 56498907) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 139105066262651)) (leaf 54628696190)) (.fork (leaf 55040553) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4440533) (leaf 1084492905179650891422031331382)) (leaf 475457037097)) (.fork (leaf 58006419) (leaf 122609976598687))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 136905641074869)) (leaf 49259331630)) (.fork (leaf 54319569) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4424117) (leaf 990405230067978467210733617168)) (leaf 467537224469)) (.fork (leaf 57105189) (leaf 112706183602251)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 713101823203087120943374598160)) (leaf 451026428647)) (.fork (leaf 55941783) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4497955) (leaf 1198399711211152762293703704676)) (leaf 35738221977645)) (.fork (leaf 58384765) (leaf 125909316690019)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 136903762026649)) (leaf 45501833335)) (.fork (leaf 53778831) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4407735) (leaf 911196409186092209084383756336)) (leaf 464584073995)) (.fork (leaf 56859399) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 140204713140347)) (leaf 443643552467)) (.fork (leaf 55597677) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4465183) (leaf 1138976170883411369896697168012)) (leaf 22541129293829)) (.fork (leaf 58384669) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 138005018599603)) (leaf 52212482138)) (.fork (leaf 54680061) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4424177) (leaf 1044890913106887354177939357734)) (leaf 472235418401)) (.fork (leaf 57613155) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 792339658304644129070137147424)) (leaf 455724622579)) (.fork (leaf 56171187) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4538769) (leaf 1247920940039705221737177612408)) (leaf 51132995575837)) (.fork (leaf 40132468775) (leaf 130307497500845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 132505178579089)) (leaf 41877512257)) (.fork (.fork (leaf 4972590) (leaf 1267728283084220669928156954752)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4292891) (leaf 822024830477183337389646970892)) (leaf 457066963705)) (.fork (leaf 56318661) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 138005287166179)) (leaf 53286355050)) (.fork (leaf 54843921) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4432411) (leaf 1049843277800734667185862017064)) (leaf 473711993635)) (.fork (leaf 57662313) (leaf 119311441764505))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 136904835801289)) (leaf 47245819920)) (.fork (leaf 53975463) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4407779) (leaf 911196409186092210184164016176)) (leaf 465926415121)) (.fork (leaf 56908557) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 653673446877058986333161201670)) (leaf 445120127705)) (.fork (leaf 55761537) (leaf 69827243663423))) (.fork (.fork (.fork (leaf 4473257) (leaf 1158785629216065251710269030484)) (leaf 35737416605713)) (.fork (leaf 58384705) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 134702322327605)) (leaf 43219853397)) (.fork (leaf 52822711) (leaf 53332690051105))) (.fork (.fork (.fork (leaf 4358465) (leaf 841863304062557166928214392852)) (leaf 461630923525)) (.fork (leaf 56548065) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 140200551833759)) (leaf 437468783299)) (.fork (leaf 55401045) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456849) (leaf 1129071441495734758279226654792)) (leaf 476933612333)) (.fork (leaf 58186665) (leaf 124802288115811))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 137997233119323)) (leaf 50601672770)) (.fork (leaf 54483429) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424141) (leaf 1010214688548219814063071363096)) (leaf 470490374939)) (.fork (leaf 57269049) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 742796666782183246296282071052)) (leaf 452503003883)) (.fork (leaf 55990941) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4506057) (leaf 1228113899115946189564484649072)) (leaf 40133315338245)) (.fork (leaf 38118957065) (leaf 129207851311203))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 133605898084451)) (leaf 42686259806)) (.fork (leaf 5021748) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4325659) (leaf 836910939368709853920291733522)) (leaf 460154348287)) (.fork (leaf 56482521) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 139104933028021)) (leaf 54494462076)) (.fork (leaf 55024167) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440525) (leaf 1079557465668652625655670014100)) (leaf 475322802985)) (.fork (leaf 57990033) (leaf 121510062301261))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 136905372803301)) (leaf 48856629288)) (.fork (leaf 54303183) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4424105) (leaf 955748349207967563039883952259)) (leaf 467402990357)) (.fork (leaf 57088803) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 703197093815532109814848192524)) (leaf 450892194535)) (.fork (leaf 55827081) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4489723) (leaf 1193447346517305449837751713954)) (leaf 35737953558581)) (.fork (leaf 58384753) (leaf 125909316427875)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 136903761928345)) (leaf 45099130993)) (.fork (leaf 53762445) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4407727) (leaf 871577492225609516479488393248)) (leaf 464449839883)) (.fork (leaf 56728311) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 140204578857083)) (leaf 443509318355)) (.fork (leaf 55581291) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456951) (leaf 1138976170883411369896697167948)) (leaf 11545476112387)) (.fork (leaf 58384657) (leaf 124806583574659))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 138004750229731)) (leaf 51944013910)) (.fork (leaf 54663675) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4424169) (leaf 1010224360840251973481320742936)) (leaf 472101184289)) (.fork (leaf 57465681) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 792339658304644129070137081888)) (leaf 455590388467)) (.fork (leaf 56154801) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4530727) (leaf 1247920940039705221736103870584)) (leaf 51129505521691)) (.fork (leaf 39729766433) (leaf 130304007577645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 132507057627309)) (leaf 42414448713)) (.fork (leaf 5014110) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4301323) (leaf 827006209981051255601953849414)) (leaf 457335431929)) (.fork (leaf 56351433) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 139104127393965)) (leaf 53823291506)) (.fork (leaf 54876693) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440493) (leaf 1064700371882249584611865968782)) (leaf 473980461859)) (.fork (leaf 57826173) (leaf 120407194820635))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 136905372803241)) (leaf 48051224604)) (.fork (leaf 54139323) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4424081) (leaf 940910596906454227163330347068)) (leaf 466194883345)) (.fork (leaf 57056031) (leaf 102815008776219)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 673482905652448238364382052364)) (leaf 448073278175)) (.fork (leaf 55794309) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4489617) (leaf 1158785629363652716748094996564)) (leaf 35737416622125)) (.fork (leaf 58384725) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 134705544077493)) (leaf 43756789853)) (.fork (leaf 53582199) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4366867) (leaf 861672762837928402911926779932)) (leaf 463107498759)) (.fork (leaf 56695539) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 140204577906811)) (leaf 440556167885)) (.fork (leaf 55433817) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4456871) (leaf 1138976170883411369896294056012)) (leaf 478410187567)) (.fork (leaf 58219437) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 138004481728715)) (leaf 51407077454)) (.fork (leaf 54516201) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4424157) (leaf 1010224360840220446634527490072)) (leaf 470758843163)) (.fork (leaf 57432909) (leaf 114912724033613)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 787387293610796814962434359326)) (leaf 452771472107)) (.fork (leaf 56122029) (leaf 88521357598865))) (.fork (.fork (.fork (leaf 4522419) (leaf 1242968575345848894931856703606)) (leaf 48933703852041)) (.fork (leaf 38655893521) (leaf 129207986053219))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 133606435217507)) (leaf 42951385169)) (.fork (leaf 5218380) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4342043) (leaf 841863304062539150880236142612)) (leaf 461362455301)) (.fork (leaf 56515293) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 139105067163771)) (leaf 434381398715)) (.fork (leaf 55056939) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440541) (leaf 1119166712108022117865006071876)) (leaf 476665144109)) (.fork (leaf 58022805) (leaf 124801482793059))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 136905641205941)) (leaf 49796268086)) (.fork (leaf 54335955) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4424133) (leaf 990414901474535384244131266576)) (leaf 467671458581)) (.fork (leaf 57236277) (leaf 112706183635021)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 732911281978543932467369525284)) (leaf 451160662759)) (.fork (leaf 55958169) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4505987) (leaf 1208304440598833875861399470184)) (leaf 35738356211759)) (.fork (leaf 58384767) (leaf 127008827564131)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 136903762043033)) (leaf 46574649350)) (.fork (leaf 53942691) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4407759) (leaf 911196409186092210183895384112)) (leaf 464718308107)) (.fork (leaf 56875785) (leaf 101716973494325)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 141304224751857)) (leaf 443777786579)) (.fork (leaf 55614063) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4473219) (leaf 1143923699357457876775989264462)) (leaf 29140078338053)) (.fork (leaf 58384681) (leaf 124807926014083))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 138005018599635)) (leaf 52615184480)) (.fork (leaf 54696447) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4424185) (leaf 1049828770395719859609753681960)) (leaf 472369652513)) (.fork (leaf 57629541) (leaf 118208171548823)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 792339658304644129070137147440)) (leaf 455858856691)) (.fork (leaf 56187573) (leaf 96211495673871))) (.fork (.fork (.fork (leaf 4555249) (leaf 1252872095844639916863203786938)) (leaf 53330676293649)) (.fork (leaf 41206341687) (leaf 132503030833297))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x484093812d026a04f40a2814d04e6055401f81f103ae0744284812304b2089c1b6823d058e070c282823304f6059c0b8817b030a063c14e81a1055e06cc2858243089e11641f9822904ba04bc09b813f028e053c13a815704fa05a40b9817d030e064414f81a3056206d428381cf03aa0b4c16b824b086a0932285c0010016002400a8003001e00141b2836705b20b6c1b98371004e087c1108223044a044c127825104aa046401f820303e214240918259044e143408582ed05720adc0da81c105620b1415381cf047e0754169830103b20b5c0ee81e308d60d24185824b021e1174105824d02060b9c1ab847a8a0b00040058009002a000c0078007002600141b2836706d20b6416d83d106e60dc41d383c7004e087c1108223044a08c4089824f04a2095408c811d024200fc10181f10a12048c12c822706da08f4286810b05da0fd41d5824304520ae412e81b5025e0ac409b813f028e053c13a815702be059c0b8817b030a063c14e81a1054e141411f81cf0602075416981d905ae07740f1846b06920c2c125810f08ba082c126810305ce0d5c23d450d8212041a284c0010016000c007800700260da41b583cf07a20f4c1d38231025204bc09b813f028e053c13a81570a12090c286823307da102c1d58241048e08a412f8131027205040a4815104ee05640b0816902e605f40c381910332142c0d081c1055e0adc0d9450d8002002c00480150006003c003801306d20f3c1e983a7078e08c401f81f103ae074413e816902e605f40c38191033206842868241081a0fac1238229058e097c0e18131057204e40da8141035a05240d2815104ee056413f816b02ea05fc0c4819303360a840d1823d035610c421981b3056e070416281cf03aa0b4c16b824b08ba0932286c0010016002400a8003001e001c009836907a60e9c118803f03e20abc0d982b70382142c123845108b61024114825f026204e40a0814902a209dc0ac827f02d605d40bf81890326066c0d182b1036a0ae40e181c9039e075416982d7049610d4126450b80120054001800f078e00fc0f881d703a20b1c16281c3039e0ae40ea82d3036a0b5c15881a3053e08f421884330496117412645098002002c00480150006003c003801306d20dac1e783d3074e08c401f81f103ae07442278459081e0fd41f983f7048e08cc1148241058e097c0e18131027205040a4815104ee056413f816b02ea05fc0c481930336068c15881b50a0e073c0ea82d305ae092c21a824c8a0f001c00983d107a606ec15c81c104860b1420782468a0b001c00983cf07a20f4c1f683f5081609041218247055e0b140d981c1056d) (ReplayFast.packedGroup 3 0x6ac11f81b306020adc0e082c5039e0b340ea824903b210bc0ee846b042e0c3411c841d077a0fa427345058002002c00480150006003c003801306ca0d9c1b4836b07a20f4c1b98371074e0f1c10f8221044608941188113049e094412a8119023a048401f81f10a12048c12c822706da08f4282824708a2116c2058409081e08cc114824304ba04bc09b813f028e053c13a815704fa05a40b9817d030e064414f81a3056206d415c81c30392073c0ea82d305ae092c21a824c8a0b00040058009002a000c007800700260d941b3836906d60f441b98371074e0f1c10f8221044608941188113049e094412a8119023a)) (q (ReplayFast.packedGroup 2 0x88c11282310226093c128825502320474090803f03e2075c0e8850902460964113836d047a1434085810d05da141412083f7081a0fb41f58243048e08cc11484ab058e097404c81c3025e030c15c8137016a06d409f81ad028e06940a782a104ea064c0ab827d02d205cc0be8187052a064414f81a30552) (ReplayFast.packedGroup 1 0x40058003001e001c009800506ca0d9c1b4836b05b20b6c1e783d107a60dcc1b883a7078e00dc006821f0442)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x100002000000000009201004101000080000000020400000000010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100002000000000009201004101000080000000020400000000010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xdc41d3821f044208941188113049e045412981170236047c092812b026604ec0a1814b04e2054c0ae827902aa08cc13983ab029a08a40a2825b027a04d4096451b8002002c001800f00260d941b3836906d60b74179837306e20e9c10f8221044a08c4089824f022a094c08b811b023e146c09a813d028a05341368273045e05541cd815d04f60594141823302de08d41ee83df075605e4114818304b60634131829b0456067c28682ad049206c416582b5058606fa28dc0010016000c007801300220d941b3836906d60b74179837306e20e9c00b821f044208941188113049e045412981170236047c092812b026604ec0a1814b04e2054c0f98513021a04b4130825b045608a41cb83d7075608cc13c827b02ca0a0c0aa816f046a09cc0bc826b030608bc0c6839b0536067c15681b1056a06fc16182cb0492108420d84c1096e03c407d80f48a2b000400282d90a26042c17681d50a3207641a481dd08d51436179801703e6108420d84d1096e03cc07d80f48a2f00040058009002a000c007800700260da416e82f3079e0f441e983a7078e005c118803f03e607c40eb81d10a260434093812d026a04f40a2814d04e605542878247058e070c28b83dd07be0fb41fa83ab0a1a09041218229036a0ac412e81a3025e04dc09f8147029e09d40ab815f02ce05c40bd8185031e065c0cf82ad03620ad40df82c30a2a08f421884330a32073c16582c50492070420c82b703660abc0d081990322061c0be817302d20a140b0823502b2106c13b815104de05241178141073604e425b826501ea08ac07d842101e6134228cc009002a00fc0f881d505a60b5c125845d04991456001800f05ba0bcc1d38017046200fc0f981f103ae144c086829d053e06840c882af030e06cc0be82b702e607040b48285058a058411a82cd02b2092413b8419083605441378149045e05041cd8139096e099407a822b01f6108407984d08a2f00040058003001e001c009801106d20dac17983cf07a20dcc1b883a7078e0034118803f03e2075c289810d046609ec0b3817102f606140c78197033e145c12083fd07ee0fac1f28243045212ac15c825d013203bc0da812f018603ec0d68137015202b405c80f7034a04fc0a3814f04ea055c13e816902e605f40c38191033206840d481b1056a06fc16181cd03a6145411e82a1053e064c0d18189035605fc0d98175056e0a1c0e08235058a0f9c1668249085e1094276451580120054001800f002e00d401f81f303e2144c086833f068210c4219851504960b4c16881cf05960764162824903d2070420c82b7036606ac153823f05fe126c10a84b706f612e228ac009002a000c007801106e60e9c00b801f006a00fc0f985130216043422e84450892093416b82d503aa07a40e782cb058a09240e08419056e132c0d98399099206ac1cd82a7096e12cc11f821503f6126a28bc009002a000c007800700260f441e3803f03e20ab40d88517047a10c4219851104860ad40df82c3039a14540b9817d030e06440cc81a1055e06cc15b81c1058a073c0ea82d305ae092c22e824c8a2b00040058009002a000c007801300220da416e82f3074e005c118803f03e6144c0868169050a09f411a815704ea053c1368147045e04fc1cd83a5026e04bc131825d045608a41cb83d707b6145422e8445049a0b5c0ea82cb0492106c22584b70996035406e80c88a2b005c01f81f303e21454125845305a61334165809d0492030c20d80a9096d1446000800b00120054001800f000e004c1b483a70462113c22c83f30a2a08a40e6825d058604bc0df8137037204fc0d98147055e053c0d082750332055c0c8827d030e05a40be81728a2f00040058009002a000c007800700260da41e883a7046200fc0f8829d03420abc0d985170486113c1f98511045210d412e824b025e0b4c09b81cf027e14240a381b5029e0ac413a81a302ae0a7c13e819102d2061c0be81728a2f00040058003001e004c008836905ba0bcc1d38017046200fc0f981f103ae144c08682b9056e06d40e082b1058a068c166829f0492064420c818702fa05cc0b4828504fa08d40ab841b04ea053c1368147045e04fc1cd8137096e04bc13180f504ba08ac07d8229072e108407883d70981143e000800b00120054001800f000e004c1b4836b079e0f441d383c7046200fc228845b08161024206840f046608a4120824304ba04bc09b813f028e053c13a815704fa05a40b9817d030e06440cc81a1055e06cc15b81c1038e073428a823d053e068c15881b50572070c0e4850f039e10d40ea82d7049914560048015007e10c4219824b049a0b5c16845138212041a288c0010016002400a8003001e001c009836906d60f3c1e983a7046200fc0f881d703a2116420783f507e60fdc1268247046608a412082d7058e09740ea81c3025e073c09b8509027e06d40a382b1029e068c13a829f02ae064413e818702d205f40b9450f80120054003801307a600fc0f881d703a2072416381cf048e0b4c228824a8a1b001c00983d107a600fc0f881d703a20fd42058243048e0ae416381c28a17002400a81d305a20b54125845d04991426003801307a20f4c0dd82b90382090c162840f048d141e0038013079e0f441e983eb07e610241208243048e0abc16281b303820ada282c20b020d) (q (ReplayFast.packedGroup 6 0x6cc28d813d035605140d1814d033609cc0c98155031209ec0bf816702ea05c40b5817b04fe06140ac818f04ee05440a481410272141c11e836d044e095c090825d025e099409b822b027e051c0a7827502ae09f4143823507e2130426181fd072212f2283c2f3053e0a740c881a1030e06a40be81b102e60ad414281bf046a0b0c20d82cb04911466000800b00120054001800700260014008836506ce0da416c82e307a2009c101851302160bb416f81d503b207840f1847908fe0b841778359020614641058431021e11a41a7808b08e602341be808908e11436000800b00120054001800f000e004c1b2836706d20dac1e883d306e60dc41d383c7043e088411282310226093c08a8253022e073c0e481c30a1a091c16281c10a0e08f4218843306da089c12b8121024e14440968243026a0adc09e81b3028a0abc0a6827302aa14240cb818f030a05ec0b8816702be09ec0ab823304ea0eac0a78229028e097409f8137025d142600282e3004e080c289810b05da067c15282ad047e06c417f82b508f206fc0f182c303b2142c0e645118002002c003801306d60fd428882328a0f00040058003001e001c009836506ce0da41b583d106e60dc41d3800d043e088411282310226093c08a8253022e046c08f851d02ca05bc0bc8183031a0a6c0cf82ad0362141c12183f507e608cc11484ab04b6026409680c3026a02a409e851b028a0534139815504f6059c2848171058605ec0df81850372063c0d9829d055e0682283c0010016000c007801306ca0d9c1b4836b05ba0bcc1b98371074e005c10f8221044a08c4089824f022a094c08b811b023e07cc28e82b7056a06cc0df82af05860684165829d0492063c0c2817b02e2059c141815f046a055c20d82750a36053c07a814701f604fc07880f3026e141c09a813d028a0534139815504f608cc1ee83df07561344114842104b6098c11545078002002c001800f002600441b2836706d20b741b98371002e087c11082250226093c08a8253022e046c08f812503e6144c086812d04c2096c1158229072e10841eb84c08a1b00040058003001e001c009836506ce0da41b583d106e60dc41d383c7001a087c11082250462044c127811504a6045c08d811f08161024207850f046608a425582430242096c04c8257025a030c113813501520db409e851b047a05140a6827302aa09ec0b3850902e2071c0bd81c1030a0adc0c781b3053a0abc0d045158002002c00480150006003c003801306ca0d9c1b4836b079e0f441e9837306e20e9c1e3800d043e088411282310226093c08a8253022e046c08f851d02ca05bc0bc8183031a145c0908257044e0db4170823d05361454123845108b6102c204840d081e08cc11484ab0482090c12d8099025a030c09a80a9027a146c0a2814d04e6055413d816702e205ec0c2818f053a068415781b3056e07040e3850d039e14240e481c28a1b002400a803f03e2075416982d7049610d412645158002002c00480150006003c003801306ca0d9c1b4836b079e0f441b98371074e003410f8221044a08c4089824f022a094c08b811b023e00fc0f881d703a20b1c0e185150486113c22c83f507e60fdc11982290956090412d8099025a030c09a80a9027a05140a6827302aa09ec0b3817102f606140c7829d03420abc0d981b9037e0b0c28d850903aa0b4c16b824b086a0932284c2f3039e0b2c2848249036a106c158823503460a1414f81730322061c0be451b801e005c0f984b706f612e228ac0010016000c007800700260d941b3836906d60bcc1e7837306e20e9c00b800d043e088411282310226093c08a8253022e046c08f81f3057206d40d68515039e0b140e082b7036606ac0d1829f0322061c0be817302d2146c12083ed07d608cc11484ab04fa096c04c8157025a030c13a8135015204f40a2814d04da09cc1178155073609ec25b8167050a05c411a817b08360614124818f05960a7416181a1037e06a415a81b08a37000c00783a704620abc0d0829d031e06140bd817102ce057c0ab8275029e146c0a3813f026d1456000800b0006003c0038013000a0d941b3836b05b20bcc17183cf06e60dc41d38017004a009c10f8221044a08c4089824f022a094c08b811b023e049409581330276050c01f81f3040607c40eb851302160bb428e81d503b207740f1846b08f6080428a823f054a0aa414f8191030e05f40b981690a1a0f5c1ed83eb0756141c1208233059a0ac412482a7053a063c0c2817b02e2059c141827b046a055420d827304d608bc1cd84cd096e027406180a88a1b00040058003001e001c009836506ce0da41b582f3079e0dcc1b883a7002e003410f8221044a08c4089824f022a094c08b811b023e00fc0f981f103ae08a412d812d026a04f40a2814d04e60554286824107da08cc255827b04fa02640b3828502ae030c0b8823504ea02a40bd826d030a08bc0c7839b053a12dc153841b035609240d982cd056e0b140e0450d8002002c001800f00260dac16e82f3074e08c401f81f103ae147415882af054e06cc14e82b7031e07040c282c502f60b340b8824902ce0a0c0af827b046a055c119827507ba0f7c0a7826d028e08bc09f839b026e1434131822a8a2b14541858357021e040c282451d8002002c001800f06ca0d9c1b4836b06e6) (ReplayFast.packedGroup 4 0x59c0d9822702e20abc1b6817b034208f40c2829d031d1476000800b0006003c003801306ca0d9c1b4836b05ba0f3c1e8837306e20e9c10f8221044a08c4089824f022a094c08b811b023e144c086851d02ca05bc0bc8183031a06540ce8515074608ac16181bf037206cc286824105560abc0d781a1033206440c3817d02e605a4285824307ea0fcc119822904fa096c0ab826304ea04dc0a78147027d142e00480150006003c00282e3078e009c101851302160434176851d02ca05bc0bc8183031a065428a8419073a092415a82b3036206f415682c1033e0a8c164829b047e08f417f8431086611e40f181d90a151436000800b0006003c003801306ca0d9c1b4836b05ba0f441b98371074e087c11082250462044c127811504a6045c08d811f0a26043428a83a304560fdc1f683eb048608cc11482b504b606c413181a9026e068409f8199028e06440a7818704ea05f40ab817302d209f228ac0010016000c0078007002600441b2836706d20dac16e82f3079e0f441e983ef06e60dc41d383c7002e0084011800d043e088411282310226093c08a8253022e046c08f81f30a26042c086851505d607fc28c81cf0a1a09041fb840d07da0fac1f28243048e08cc2558229058a0264062825b0382030c06e812d056e02a405580d7026a))) (q (ReplayFast.packedGroup 2 0x145c0f1812108f2095c17082268a3b00040058003001e001c009836506ce0dac16e83cf07a20f4c1b98371074e0f1c10f8221044a08c4089824f022a094c08b811b023e0494289810d0a2a0e8c1158261026a04f40a2814d04e605540e381c10a3a091c205840d081e143c11982410486048413d82b704ae) (q (ReplayFast.packedGroup 1 0x2c001800f000a0d941b382e306e60dc4013821f04420894089824f022a094c08b82030a26042c08682ed0a2a10641ce82490a3a0b2c0ea851903b2) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x100002000000000009210004101000080000000020400000041120260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100002000000000009210004101000080000000020400000041120260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5b6)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x200220 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4fa28ec00100160024001800f06ca0d9c1b78371074e0f1c10f8221044a08c4089824f022a094c08b803f03b20b5c0ee81e303ce07a412684610a5205bc0bc8183031a14ac11e833f06820db419e822704ae0484093812d026a04f40a2814d04e605540ae851d047e0a940cb818f030a05ec0b8816702be143c0ab812f04ea04dc0a78147027d1476000800505e20bcc1718027005e00d4101851b0216043417683bd073e104c17f849908f2126c10783030726085408784910a0a08e408282930a3a05ec074817101da0a0c0728235085213e2295c0010016000c007800506ca0d9c16c836f06e20e9c10f8221044a08c4089824f022a094c08b851b02160bb414e829b031e0a940c2823f02f60bfc0b8816702be055c13a814f028e04fc09b812f0a1e048412b82270a4e11aa294c0010016000c007801306ca0d9c1b582f306de0dc41d38017043e088411282310226093c08a8253022e046c08f8125025604cc09d8143029609c40a9815b03e6146c085810d073e104c0b2828104f208d411984050852106c1ee84f909a603e407d80f28a4f146c08683bd03060a440c6823905360c34152823e8a4b000400580090006003c0038013000a0d941b382d907a20f4c1b78371074e0f1c10f8221044a08c4089824f022a094c08b811b023e049409581330276050c0a5827102a6056c0b1816d02ee06040c5851b0216043417683bd033e065c0c7818502f605c40b3815f02ae09d40a78147027e04dc097850f0242095c113836d05c208f4252829905360124151818d00c608fc147804f04720c34235450f8002002c001800f06d20dac1d38231024e09740968229026a0eac09e8233028a09ec0a6815504e51486000800b0006003c003801306ca0d9c1b4836b06de0dc41d383c7043e088411282310226093c08a8253022e046c08f840b081208cc114827d04b6055c0968275026a053c09e8147028a04fc0a6813704e604bc0aa825d04f604840b3825702e2089c0bd836d030a08f414e818e8a23002400a800700260f441e9803f055e06cc0dc81bf0a22090c2278459081e092c126824705ae0b0c16881cc8a23001c00983d30a220adc12382c50381148e000800b0012000c007800700260014008836506ce0da41b582f105c60f441e9836f06e20e9c1e38027001a087c11082250462044c127811504a6045c08d811f007e080c0f881d703a2146c085810d05da0ef41fe83f7081a0fb41f58243048e08cc11484ab058e096c04c80df038604b406180ed057204d405c80bf01d606d409e81ad028a06940a6827302aa09ec0b3817102f606140c78197033e069c0d782b3037a147c0b9817d030e06440cc81a1035206c429185210a26143c0e781e303ce14540d981ab03460a9c0cd829f047e064c11e82ff052a0cfc19e847904720e4c24845218002002400a8003001e0bc41d383c7006a00fc0f881d70a36042c08683bd073e104c226843109fe08f4150829f0326068c1548295035608fc11c81b3069a0d4c28a82b7039e0b3415f81d5049209140ec842b08c2079c27c82150925148e00480150a46113429045238012000c00783c70a26143c0e781e90a2a06cc0d581a3054e0a7c11f823d05fe0c9c19f83410931148600480150006003c00283c70a36042c08682ed077a10c41a8823d05420a7c0c981a305520a540d5823f047206cc1a683530a2a129c0e781ed03b2075228fc003001e001c00982dd05e60f3c1d382310a36042c0868413072a05a4142827d046a055c1f3827509da053c1f88147045604fc09b82628a3b0044122840108c2115427a451b8212041a28bc0010016002400a8003001e001c009800500220bc41e783d306de0dc41e3800d007e090415781b3037206fc28b843b08b2103c1fa83f3086e093412384ab05ae0b0c04c81d50186073c16580af016602dc05e82c5049213a415e84d909b609141c484cf085213c228bc0010016002400a8003001e001c009836906d60f441d38231007e090c15b851708b6102c204824d046608a416b825d03aa04bc0e78137039204fc0e181470572053c0da82750562055c0d1827d053e05a40c88173030e05f228bc00700260f4c01f81f103ae074412382c70386145c15c8173036a05f4158818703460a7c0c845198002002c003801306ce0dac17883d300620684152829d047e063c14882390926124418482110915145e000800b0006003c003801300220dac17983ef078e005c01f81f303e2075c0e082bf058a09140e782cd0802075412482d7049a118422a84f5017a036407480c301ba03b404d80a30196033c07084e90a2e08cc275827b07ae0f6414284c7046a0de41ba841b0975145e005801307ba0f8426d4515800e004c1e883d307ee10341218247056e0b140e045138012005401f81f103aa0b4c16b824b08ba0932288c009002a001c00983cf007e114422d840d0496093412082d7055e0b440d981cd056e071c0e0450f800e004c1e783d107a607642858243056a06fc28681cd038e0b0c0e08247056e10340d982af04811436004801503a60b4416a824b08ba0932285c009002a001c00983d3089e1164207824b049a091c16a82c1059e072a284c00700260f441e981bb0572070412182c5081e091a283c00700260f3c1e883eb07e6090412182b1057206d2282c20b020d) (ReplayFast.packedGroup 6 0x8f414d852b053a14840c78247030a0b140bd81c102e2059c141815f0a3a08d40ab824304ea0adc0a781b3028e0abc09f8241026e0ff41f683eb07ce12ac114809904b6030c13180b904560fc427645198002002c00480150006003c0038013000a0d941b382f105c60f3c1b78371078e009c10f8221044a044c127811504a6045c101851b0216043417683bd0a3208f41a0843108660db419e85230a26089c12081cf04ae149428881210342143c0cc8167032205c40bd81850526063c11c8197054a08fc17f8327093201dc048807d012e01b40498491072611e228cc0010016002400a8003001e001c009801106ca0d9c1b583cf07a20f4c1b78371001a087c11082250226093c08a8253022e00fc0f881d703a2142c0b2816f02f2060c0c6829b0a56146421a84330a4e0bfc170823f044e095c09081270a1e059c0b8817b030a063c14e82a70a12073c169824b08a2113c223824704860b1c0e182b90a0e06d40d682b10552090414f83ed032208cc2558187013205f406181730172147a293c00100160024001800f000a0d941b382d905c60dbc1b88027043e08841128113049e045412981170406146c085810d05da0ef4285816502de05e4293812104ae089c235804f00ce02140ee806300fa021c0ec804700ea01dc04081d508f611e40e7835706c20e4c28481030416043c28a82390522063c14e82a7047e0c0c24c45158002002c003801306ce0dac17883d30062146c08683bd0926124417c82110915149e000800b00120054001800f000e004c008836906d60bcc1e783d107a60dbc1b883a7001a08c401f81f103ae074428d810b021a104c1ca850f02ce05c40bd8185031e0a742938509039e0b341698249049611442278447048e090c16381c30a0e0ae411481b504ba06b4158812f034a090409b82a107da04fc0c982330956051c0c48099029e05fc061827502ea02e40ab827d050e08d421283e709d9142628481b50a29149e000800b000600141b2836705b2146c08582ed0a4e11a4235804f00ce0214031807d010e011c03a80810a19149e020808300c6021c02a805900fe143228ac00700260f3c0d582b10366145412045198002002c00480150006003c003801306ca0d9c1e7836f06e20e9c10f8221044a08c4089824f022a094c08b852304820abc0d9851902ce05c40bd8185031e0a74293822704ae0484093812d026a04f40a2814d04e6055429481b505620a9c11f82ff0a5a073c288844d086211a4020806500c601f4026805500c201cc28b452d8002002c004801500060d941b381d50a260764226843103b6078c0f684690a2e019403e80728a53002400a800700260f441e9803f03e2075c0e88509039e075416b824d08b611641238243058e070c15c45098392070c28445178002001400882d905c60094013802f0406146c085810d05da0ef41cf847b08f20804175839308ee129c1fc8351069e043c282810506fe145c10784668a1b00040058007002600141b3836b05e20b8c1e980270062080c28d810b021a0bb41de81a3054e0a7c11f819105fe0a4c23c82390726124424982f90422122a293c0010016000c0078007002600141b3836b05b20bc417183d3004e00c4101851b0216043417683bd06da0b84235804f00ce02140ee806300fa021c0ec804700ea02040ea8479039e0e4c0e481c30a1206d415881a3053e064414982390922124c17c821109151466000800b00120054001800f000e004c002836506ce0b641e883d306de0dc410f8221044a044c127811504a6045c28d810b05da143c28e81210486095c15b822703820b8423581c703ba07340ec81d303aa0b540e7824d058a116c123452b8002002c001800f000a0d941b382e306de0dc4013821f04420894089824f022a094c08b82030a36042c08682ed077a142c0b2816f02f2060c0c681a10a560a9414e804f00ce021411f818f00c601f404382ff030a011c03a808102f611e40b8839302ce143c0908257044e0db429385188a1700040058003001e0d941b3836906d60dbc1b883a7043e088411282310226093c08a8253022e046c08f8125025604cc09d8143029609c40a9815d04f20554119827307560534114814504b604f409a812c8a3b00040058003001e001c009836506ce0da41b5836f06e20e9c10f8221044a08c4089824f022a094c08b811b023e0fd41f98233045209ec12d8155025a09cc09a814d028a04f2292c0010016000c007800700260d941b3836906d60f441e9836f06e20e9c1e3821f044208941188113049e045412981170236047c092812b026604ec0a1814b04e2054c28981cf0a2206840cc8191030e05f40b981690a42091c1628525055a06c40db81bd0a3a0ad412183f507e6142c119822903ba09e413e816502ae05bc13a8179029e060c0a3818d027e14ac09b823d025e0db412e82270242095a28ec00100160024001800f000a00441b2836705e20b8c1b78371078e009c10f8221044a044c127811504a6045c101851b0216043417683bd037e0af41618245039a0b2c20382490a3a0b44286824b03ba078c0f3845f0a5205bc0bc8183031a14ac11e833f06da0cf411382570242143c0b3817102f60614149818f0472065c24882a5072608fc17f84788a1f000c00783a70462057c2878157025e09d409b814f028e)) (q (ReplayFast.packedGroup 5 0x8f428d82ff05c208fc11382570242049c287816702e205ec0c2818f053a0a9c28481cf05a6148c21a824b08a2113c223824704860b1c0e182b90a0e06d40d682b10552090414f83ed032208cc2558187013205f406181730172147a291c00100160024001800f000e004c1b28367079e0dbc1b883c7043e08841128113049e045412981170a320cfc11e851b05fe0b8411f822704ae0484287816702e205ec0c2818f053a0a9c2918529048206d4158451b8002002400a8003001e001c009800505b20b8c1e783c7004e00fc10181f103ae146c085810d05da0b7c1de850b02ca05bc0bc8519067e08f429081cf059a0754169824903b2076c0f081e303ca11ec289843506aa148c2948473048206d4158852b0416043c1a58347047e08e41538291053a063a295c10307020412289c0010016002400a8003001e001c009800500220d941b3836905b20bcc17183cf07a20f4c1b78371078e005c00c8029005a003401f81f303e2075c0e8851b0216043417682df077a142c0b2816f02f2146419f823d0a26092c1ab836306c211442278103048e090c10582c7021e070c1d783b1075a0ae42338473036a07d41be81ad08e201a4044807d011a01c4045846508d20834243830b05fa0c74102823f04720aa4148829f031e0a5c0c8829d04760a4c153841f02f60ac4283817104820a0c1f68235095610941f3809909a2030c05845218002002c0048003001e001c009800506ca0d9c17183d107a60f1c01382030a36042c08682ed077a146419f823d0a12068c14f8191030e05f40b981690a420a9c11f852b02e205ec1498239069a0c341878469021e0104047850500c6025c0818055012a11ec1ab84a48a57000400580090006003c0038013000a0d941b382f305c60f3c1e8836f06e20f1c013821f04420894089824f022a094c08b82030a36042c176850b02ca05bc0bc8183031a146419f823d053614ac0d481b102ce0a0c287851d046a04841218257056a089c0df83490616043c28281030a4a07640f1847b06ae148c28882408a4b002400a8003001e001c00983cf07a60f1c285816502de05e40c1818d0a320cfc11e829b0a5607542928241055e06cc15b81c1038e0b140e6824705a2114412545258016000c0078007002600441e783d306de0dc4006851b02160434209839507fa10341f683eb07ce091c25582c301320b2c06182490172109427645218002002c0048003001e001c009801106ca0d9c1b482dd05e60f3c1e883d306de0dc41d383c7001a087c11082250462044c127811504a6045c08d811f0a36042c0868413072a142c0b2816f02f2060c0c68519067e) (q (ReplayFast.packedGroup 1 0x2c00480150006003c003801300220d941b3836b079e0f441e9836f06e20f1c006821f04420894089824f022a094c08b803f03e2075c0e88519067e) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x100002000000000009221004101000080000000020400000041120260 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100002000000000009221004101000080000000020400000041120260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x5b6)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x200220 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x87c11082250226093c08a8253022e14340908257044e145408582ed06020d2423545158212041a287c0010016000c007800700260d941b3836906d60dcc1b883a7043e088411282310226093c08a8253022e046c08f83ed07d608cc114827b04b605540968273026a05340a2813c8a2700040058003001e001c009836506ce0da41b583cf06e60dc41d383c7043e088411282310472044c127811504a6045c08d811f0a1a048412b822706da08f40d582af0346090414f83ed07d6064411982290526096c0bd812d02e204d40b3813d04f605140aa827302991446000800b00120054001800f000e004c1b2836706d20dac1e783d306e60dc41d383c7043e088411282310472044c127811504a6045c08d811f007e07c40eb81d10a1a048412b822706da08f422c840f07ea0fcc1fb824d048e08cc114824105ae0b1c12d81d5038604b40e781350a0a04f40da8145056205340d18273053e05540c8827b0526059c0bd81708a1b002400a8003001e001c00983d107a60e9c1e38231047200fc0f881d703a2049c0968135027a05140a6827302aa14340b3817102f60a4c0c88199034214440d98513086a10c411e829f0346141c12382c70386143c0da82b90a0a090c0e7845903aa0b5c126450f835a06942874507801200540038013079e0f4401f845b081a103c126824104860b5c15881d5036a073c15c81c90385144e00480150006003c003801307a20f4c1e3803f0a26091c228845b081e142c125824303460adc14f81c1047a071c21981cd049a0b5c168451380120054001800f000e004c1e783d1078e00fc0f881d703a20b1c0e185130486113c1fb85070496090421982d3047a073c14f8505034606d4158451380120054001800f078e0ae415b81b5038206b416281a5039e143c284843304791446000800b0006003c003801306d20dac1e783a7046208e40d582af034609040cd83ed07d6064c1198229052a09740be812f02e604dc0b4813f04fa051c0ab8275029d143e000800b0006003c003801306d20dac1e783a7046208e4150829f0326068c14a82b102fa09040b983ed07d605a4119822904fa09740ab812f04ea04dc0a78147027d1436000800b0006003c1b4836b074e08c40af827b02ae08cc13a83ab029e08a40a3825d027e04dc097450b801200540038013079e0f4401f81f108a21034207824b0482090c16982b1039e06d40e481c3057114260048015007e07c40ea82d305ae092c22e824c8a0f002400a800700260f3c01f844f08b20fdc125824d04820b5c15782d1036607340dc82c3037d1416003801307a20f4c0dd82b90382090c162840f048d) (ReplayFast.packedGroup 4 0x3c003801306ca0d9c1b4836b06e60dc41d383c7043e088411282310472044c127811504a6045c08d811f0a1a048412b822706da08f428d840b0812142c11982290346096c14f812d032204d4149813d02f605140b8814d02ce09cc13d81548a2300040058009002a000c007800700260d941b383d107a60dcc1b883c7043e088411282390226093c08a8253022e00fc286812104ae089c1b6823d0a3205940b781790522063c14e81a10a2606cc28d85110a12090c0e782b70382071c16281cd048e114422d824b049a0b5c168451b8002002c00480150006003c003801306ca0d9c1e783d107a60dcc1b883c7043e088411282390226093c08a8253022e00fc0f881d703a214340908257044e0db411e851902ca05bc0bc8291031e0a740d08513036610d42888243056e07040e381cd03a6146c0ee8517047e0a9c2838247058e070c15c81b5035a0ac41548241053e143c0c88167052605ec0b8451b80120054003801307a6076416a81d5049a073c22d82c5048d1466000800b0006003c1b2836706d20dac1b98371074e087c11082250462044c127811504a6045c08d811f024a04ac099813b0286052c138815302ba09e40aa823304e60eac0a68229028a096c09e81350259145e000800b0006003c002836506ce0b6416d837306e2)) (q (ReplayFast.packedGroup 3 0x5ec0b845138002002c001800f06ca0d9c1b98371043e08841128113049e045412981170a1a048412b82270a26076418085148a2700040058009002a000c007800700260d941b383d107a60dcc1b883c7043e088411282390226093c08a8253022e14340908257044e0db411e851902ca05bc0bc8291031e0a740d08513036606e40df851b0a16091c16181cd03aa0b440e7824b058a113c0e082b704851456000800b0006003c002836506ce0b6416d837306e2009c10f8221044a044c127811504a6045c101850d0242095c113851502160bb428881dd03c611ac185810f0416040c173835708f5142e000800b0006) (q (ReplayFast.packedGroup 2 0x7c40eb81d10a36142c12382c7038614340da82b90a0a090c0e7844f05a6092a286c0010016000c007800700260d941b383cf06e60dc41e3821f0442089411c8113049e045412981170a1a048412b822706da08f428c816502de05e4148818f053a144c11f82a7035a0ac41548241053e143c0c881670526) (ReplayFast.packedGroup 0 0x48015000e004c1e883d3007e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x100100000000000009000004100000080001000020400000000000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100100000000000009000004100000080001000020400000000000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7c40eb852302160bb40e082bf058a073c16681d50492076416b81ed049a129c1fc834f06a2043c122820b08060ffc2848461020a03f422a810101fe13d228ac0010016002400a8003001e001c009800506ca0d9c1b4836b079e0f4c1b98371074e003410f8221044a08c4089824f022a094c08b811b023e00fc0f881d703a2148c08582ed08b2103c1fa83f307ee09341238233095608a412082d7058e026412d81d5018604b40e780a7026a142409e8145029a09cc0aa827b02ce05c40bd8185031e0a740d082af036606e428281bf048a0b0c1a881cd094e074c0f682d48a4300040048003001e001c009800505b20b6c1e883d3078e148c08582ed0a42073c0e481c30a2a08f4252851d0092018c0278527047e0c04186846a8a4f002400a800700260f441e9803f0a4e091c16281c10a1606cc0dc82b7037e090c161844f08b20734125824d05ae0b42285c0010016000c007800700260d941b3836906d60f3c1b98371074e087c11082250462044c127811504a6045c08d811f03560a9c14e818f030a05ec0b881670a1608cc1f683ab048208a4157825b054a04b414d8135031a04f40c1814502f205340b7827302ca05740aa450b8002002c001800f000e004c1b2836706d20f3c1b98371074e087c11082250462044c127811504a6045c08d811f024a04ac099813b0286052c138815304f209ec0b2815502de09cc0bc814d030605140c6813d053604d4152812d055e096c12083eb0451149e000800b00120054001800f000e004c1b2836706d60f3c1e8837306e20e9c10f8221044a08c4089824f022a094c08b811b023e049409581330276050c0a5827102a600fc228845b08161034207824b049a08cc120824305ae09e41688165039a05bc0e381790382060c15b818d03660a6c15782a48a2b00040058009002a000c007800700260d941b382db05e20f441e9837306e20e9c0138035043e088411282310226093c08a8253022e00fc1018523021a0cfc1a0836d067a0cec11382570242049c0968135027a05140a6827302aa144c0b3817102f606140c78197033e14540d881b7037a149c284850b04860ae415a81b5037e06b40e281a50396145c12384410886114422d85110496093404c82cf05aa0b5c06181e705a202fc060848d0592140c10a8249083213ea28bc0010016000c007800700260da41b583cf074e08c416282c303820af40e682b7048a06cc28b8241055e06841528199047e06440c3817d051605cc0b4828502c2056413b81510292143428d826704d2051c09b814f025e09d412e8157045209f41d582328a1b0764286451b8002004416d82f107660ddc00b801903e607940f3848d060e08d41dc84af03ea146a28bc0010016001c009836b07da145c119450b8002002c00480150006003c003801305b60bc41e983ef06e60dc41bb8017004e00d401e800d007e07cc1018523021604342278459081e0fd41f9850b0496093412384ab03ce0b5c1608099018a124424682d1018603742088215059202a405f80c101b60924281841909f612ec10e839b077e13da293c00b0006003c0038013079e0f441e9837306e2003405380e7018603b404c80e10a0e14441208247058a0704293824307ea0fcc255452780020b6c1788523021a0ad415b81bf03660b0c15781cd059606841528249033208fc20c82970a4a12340f381d90a1914961bb8017006a07cc10a830909760efc11d45238212041a28dc01107660ddc00b81f3096212bc1c783b5045a08dc199832b0909145e000800b0012000c0078007002600141b482db05e20e9c01a823107d6141c114809904ba030c09780a7015204dc284813f048a051c191814f04ea055c13e816902e605f40c381910332145c0f381eb0a36147419e848d042a147c1dc8521039e0b140e082b7036606ac0d182a7033608fc0c98307031208d40bf8175050d14860048015007e07c40ea82d305ae092c22e824c8a3f003c00883b306ee005c0f984b1095e0e3c1ba8105096a12ec083810b073e043228ec00100160024001800700260d941b383d107a611a4252808f012e025228dc009002a000c007800500220ecc1e38377002e00bc0f9843106a208f4150829f03260aa40c4823f051a1464195820f046e0ed4257451989420cdc24e451780120054001800f078e076428681d50862073c11e82c5053e07040d182b7036606aa28ac0010016000c007800700260da41b583cf074e08c40d482ad034209040cc83ed07d606441198229030e09740be812f02e604dc0b4813f04fa051c0ab8275029d144e000800b0006003c1b4836b074e08c40af827b02ae08cc13a83ab029e08a40a3825d027e04dc09745118016000c007800700260dcc1b8800d08161024255450f8002002c00480150006003c003801306d20dac1e783a7046200fc0f8845108b6102c204840d046608a4120825d025e04dc09f8147029e09d40ab827d02d205cc0be8187032206640d082af03660adc15f81c9039e075416982d7049610d4126450d801200540e982d105aa092c22e824c8a17002400a800700260f4c2278459081e092c126824705aa0b0416781ca8a1300441d98377002e07cc20183ff0961141e0058003001e001c009837306e200341f683eb09551416003801307a20f4c15f82bd056e0b14121840f048d) (q (ReplayFast.packedGroup 6 0x75c0e88523021604342908435086608f428e82c70586070c0e6850d03b207840f181e703d6146c1c9852b0206082c087851f04860adc15c81c1057e06d416281cf059a0b4c124824b088e1114296821b08060ffc284845f014e034c07e80c301ba040404c80c701fe141c27982410852109c15882a7053a063c0c2817b02e2059c141815f046a055c17a82750456053c0a3813f026e098c12d822907aa0f64262452d8002002c0038013000a00441b2836905b20f4400b81f30a46042c17682df0a420914191835d066211cc25084a306fa11c4192832d0086118c031804a8a3f00040058009002a000c00780070026001400882f107660dcc1b883c7005e003401f81f10a4210d428c8439089e0fd41f983f7086e092c25582d30132073c16580c30a0a092405380a9015e02cc05b850909d20914191835d06621284107851f09ba106c267452b800a009c101852302160bb429082e706ae11fa28dc0010016002400a8003001e001c009801106ce0dac17883d107a60ecc1b98371078e00ac0188035001a00fc0f88521086a10cc28c8515042a14a410882f90916011c031805b092a081c17b831f0a36090c21c844f07ea0fcc1fb8437049612ac1698099039e030c28280a7015e02cc05b8509099e13a429584d48a37002400a8007002600441f78377002e00f401f81f303e2075c291810d0a42115c21a82b70572070415f81b5058a073c16682d30492092c20c8451088e1114225851b0416043c295850908be029c07380c301da029407080e5097613ec1cd83bf043a13da295c005048a0c8c198849c8a53000416d82f10a32124228ec0010016000c007836506ce0da41b5837306e20e9c10f8221044a08c4089824f022a094c08b811b023e049409581330276050c0a5827102a6057413c8155046609cc1d5814d0452051412d813d026a04b228dc0010016002400a8003001e001c009800500220d941b38369079e0ecc1b98371074e0f1c1bb8017004e00d410f8221044a08c4089824f022a094c08b811b023e07cc1018523021604341768521086608f4081810505ce0d5c1c1838f08fe12b41c982e9014e034c07380c301ba03b404c80c701c2038c283824105620a9c14e818f030a05ec0b8816702be055c13a814f028e04fc09b8515042a12e41ca84c507b20e1411484bf04b6098c115451580020b6c1788519092514360048015000e004c1e88521086a075416881cf04960b1422781c1056e090a28cc009002a000c0078007002600441e883d307660f1c1bb8017006e07cc2918521086a10cc11e82170a3207640ea81cf0a1a0c3417e823f021e142c10581b3020a06e41c1838f037e12b405380c30132144412382c3058a07340e082d1056e092c22782428a1b00040058009002a000c0078007002600141b2836706d60b6c17883d306e60dc41d383c7004e00c410f8221044a08c4089824f022a094c08b82030a46042c08682ed0a42115c219823d044e11a412b804100ca020c090806300fa021c093805500b2017c03d807f025a04d409e8145029a09cc0aa851302ce05c40bd8185031e0a742868311061e043c105810305ce0d5c1ad847b08fe0c4c1c984a9091e0d7c108848a8a3300040058009002a000c0078007002600141b2836706d60b6c17883d306e60dc41d383c7004e00c410f8221044a08c4089824f022a094c08b82030a46042c08682ed0a42115c219823d03c6079c0f581ef0a32089c234825701060484043812700fe04b409a813d028a053413981550a26059c0b8817b030a063c14e850d06220c3c087820b02060b9c1ab835b08f611fc18983930952123c1af82110915143600480150006003c0038013079e0f441e983c7007e07c42908435086608f411f850b054e06cc286824708a21034207824b0482090c16982b1039e06d40e481c30571143601f81f103ae074416381c30a1914660018005004e080c291810b05da148417d82fd021e082c08182e706ae11ea286c0010016002400a8003001e001c009800506ca0d9c1e783d106e60dc41d383c7043e088411282310226093c08a8253022e00fc0f88521086a10cc11e822708d2095c020812100c6049c02e812d092e04d41d883af027a05140a6827302aa144c0b3817102f606140c7829d054e14340e082bf058a073c169824b089e090c15c81b50562090428380990186029c284824506461462286c00700260f3c1e881bb056e06d412182b107ee0902290c0010016002400a8003001e00141b2836705b20f1c1bb80270406148c08582ed05be1484226843106a608f4286823f0a1606cc28a8355068e0d14087846904160104081810500c60b9c028805300aa11b4239838108f514560038013000a00441e883d307660ddc00b803f03e607c40eb81d10a46042c176851504860adc0e081c7039a074c28d81ed094e0d3c087820b020a0e0c1c784ad014e030c04c8511048e0b1c28e451b80120054003801307a6076416a81d5049a073c22d82c5048d1436000800b0006001c009836506ce0dac16d82f107a600c41a685270a2e11a4020808300c6021c02c807f0926124418482110915145e000800505b20b6c291810b05da0c0423545278002002c003801306ce0dac16d82f107a600c4027808500c6021c0238081092612441848211091514760028011007e) (ReplayFast.packedGroup 4 0xda41b583cf074e0f1c1188521086608f40d582af0346090414f83ed07d606441198229030e09740be812f02e604dc0b4813f04fa051c0ab8275029d149e000800b00120054001800700260d941b3836b07a600c429084330a32142c29385150a2e0c2423480410106018c043805900fe14a4108848a8a5700040058009002a000c002836506ce005c01381f30406148c085810d05da1484219850b0a3a0b9c1ab852b08f60e4c17483010a2a11a4183804108c6018c025451d8002002c004801500060d941b3852108661464285805500ea018c03e804100ce145c23445158002002c004801500060d941b385210866146428585150a4e016428b8063008211a2285c00100120054001800f000e004c002801105e20f441e983b3078e009c0178039001a00fc10181f10a4604342908457086a10cc11e8519047e142c0d981b9037e1474123844108861144205840d081e1444125824301320b4c15b80c3039e070405380af016602dc05f80c1039214140e3850909d2140c0e682cb048a0b44124832306ba076420c84fd09f607ac10c8423093e128c267820f07f20cc426b451d8002002c00480150006003c003801300220d941b38369079e0f441d9837306e20e9c1e3803b043e088411282310226093c08a8253022e046c08f803f03e2))) (q (ReplayFast.packedGroup 3 0x63c14e81a10a2a06cc0dc81bf0a3e091c20785110486026428780c30a5a029c284451f8002002400a8003001e001c009801105e20f3c1e883c7005200e401d803f03e2075c0e88523021604342908435086608f4285852b0206082c087852708220b1c16181c30a3e090c15b82b903820afc0da82c50a5a073c166821b08060ffc203850905a6092405380d301ce03f41258419018603740768101088a117c04c809f01a2038407f85010a0e13cc1e48241043210a415881a3053e064414b81870a4a05f41458173050a08d4182848106320c6c102823704760ed41e684de8a2b00040058009002a000c00780070026) (q (ReplayFast.packedGroup 2 0x1f4172836100de01dc2318307093514ae000800b00120054001800f000e004c1b2836707a20f4c1b98371074e0f1c10f8221044a08c4089824f022a094c08b85230a4210cc11e852b0206082c087822708d2095c020812100c6049c029805700be04b409a813d028a053413981550a26059c0b8817b030a) (ReplayFast.packedGroup 1 0x9000a005c01381f30406148c085810d05da148428c850b0a3a149c1c9852b0a2e0c04033847908fa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x100102000000000009202004101000080002000020400000041010260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100102000000000009202004101000080002000020400000041010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x45412981170236047c01f81f303e2075c291816502de05e40c1818d032a067428e838d07fe0e1c1c583a907f60e3c08281070a3e04340878517048e141412482cd058a070428a8241055606bc28d824307ea0fcc283850f046608a404c81a104b6030c0cc812d0152064409a84b9030e04f41e0817d028a05cc0a6816904e609f40aa815704f609d4142814f046a051c17a813f045604dc131451b8006003c0038005078e148c0b2816f02f2060c0c682b7056606cc157851b05860b2c0ea851303b208f40f5829b033e0a94156823f03620ad415e824506620ca424e83210941146e0048003001e0f1c291816502de05e40c1818d032a06fc15d82b5048a06c4156819f05460a6c11f823d067e0cec28d4515800e004c1e783ef06ee005c01c81f307d2105c2888099018602a405c80bb097213b41e0821909dd14160058003001e004c1b9837106ee005c00681f3083a10b425c80a901aa030c06e80990192033426583db09560f741f184e28a2f00540098441087a145c2658099018602b2287c009002a001c00983cf07a60ddc00b803f03e607c42278459081e0fdc28382470482026415780c3036602a40dc84b9037e107416182490596075416982d7049610d4126451b8002001c00282d905e20cc4194848300d601f403c849d0642128228ec0010016000c007800700260014008836506ce0f3c1e883d307660dcc1b883a706ee005c00e8027043e088411282310226093c08a8253022e00fc0f9820303e2075c0e8851d0186026428385110a2e090c1208247058e070c15c81b50562146c087851f0206041408482e70706042c25682ed01ce03b407084b90966143c20e83c3073607e40d08249033206440c3817d02e605a40b0815904ee141411382570242049c0968135027a05140a6851504e608bc0aa82eb062e0bbc28c847f02ce01540b8806302f601140c28475052e0ce411d45058002000c00782d905b60f1c01382030a4605940b78179030606341b6823d0536067c15282ad047e06c418082b5037e0b0c16581d503b207740f1846b08f60d241ab85048a3f082c083451b80020024001800f000a0b6416d83c70062148c0b2816f02f2060c0c682090222041c085810d05da146c19e82110a3e142c11e80470536018c0278525054a08fc180830b08d5149600883b306ee005c01f81f303e2075c28782af01aa03840d980dd01da0adc06680e7038212c416283cb076e0b34272842d0491146e001800f000a00441d983c706ee005c0f9852302ca05bc0bc8183031a146c1b6823d0536067c2928301047e0a9c152829d0a1e0abc0c780e10a1206cc0c280ed03aa0adc0bd828901ce076415f8171096207ac141840307760ee411a8245046e0cbc1918331066a128a292c0010012001400882d905b60ecc1bb8017004e00bc0f982030a4a143c15780e10a1206cc07681d5056e039c0ec82bf096207740f181eb041e100c235824507620d0c191850509420d8c23d452580020b6416d8377002e07cc1528521047e0924185841d08d612e40ee850903b20752291c0010016000c007836506ce0da41b5837306e20e9c10f8221044a08c4089824f022a094c08b811b023e049409581330276050c0a5827102a6057413c8155046609cc1d5814d0452051412d813d026a04b2290c00105b20b6c0cf82a5055a08fc0d8830106160ad423581bf03ba0b0c0ec81d50595146e000800b0006003c1b2836706e60dc41d3821f044208941188113049e04541298117044e095c0908127025a04d409e8145029a09cc0aa851902ce05c40bd8185031e065c28d819e8a3f0004005800900060d941b3833d08d2142c041808700fd1476007801107660ddc00b81f3014e02a425683750965146e0038013079e0f441e98377002e00fc0f981f103ae074428385110a2e090c1208247055a0b1c0d881c3056a0ae40df81b505860ac40d1851b0a26142416584b9083a092228dc0010016000c007800500220d941b383b3078e0ddc00b802f03e608f4234829d053e01040d0819100c6143c157818700be03840d9817d051603b415b817301ce0afc14284b1041e100c1dd83b9048a08dc11a8323065e0cd424f45198002002c001800f06d20dac1d3823102be09ec0ab823304ea0eac0a78229028e097409f8137025d145e0058003001e001c009837306e20034205840909551456000800b0006003c1b4836b074e08c4136826f04ea051c0ab813f04fa04dc119812f0756097411445138012005421884330a0914460058003001e001c009837306e200341f683eb0955143e0058003001e001c0098011079e0ecc1b9837106ee005c006803f03e607c40eb84b9096610741ba8249095a0b3405382c50186070404c82b703660abc12083ed07d612aa286c1a90a1a06c2284c00b002a000c0078007002600441e883b306e60f1c1bb801703e602a406a80e10186037407680990142033407385070962090c1e583b70a12139427383c5087e0f8c270450d800e004c1e783d3056a0adc0df81b305860abc123840d0481142e000800b000e004c1b3836b07a600c410884888a1300540038013079e0f4c2168441082e0924123824105960b0c15681bf056a06c2283c00b0006003c003801306e60dc400683f507e612aa282c009002a00fc0f881d505a60b5c125845d0499) (q (ReplayFast.packedGroup 5 0x14008836506ce0da41b583cf07a20f4c1b98371074e0f1c01c821f044208941188113049e045412981170236047c01f81f103ae146c085810d05be0ef428e841508320e741d083a50746092416685150486148c12083e907fa10341f683eb0a22091c119822901320b1412d80c3038204b405c82b7026a13b40d9813d043206ac0a281a30a32068428682cb03aa144c0ec823d03be0a7c0c8818702fa05cc0b4827d02ae09d40a7826d028e08bc09f813704c608ac172831508dd1466000800b0006003c003801306ca0d9c1b4836b079e0dcc1b883a7078e087c11082250462044c127811504a6045c08d811f0a4609041f683eb046608a412d812d026a04f40a2814d04e6055413d816702e205ec0c2818f03320a740c8823d030e0db40be822702e6095c0b4812104fa09740ab812f04ea04dc0a78147027d148e000800b00120054001800f000e004c1b2836706d20dac1e883d306e60dc41d383c7043e088411282310226093c08a8253022e046c08f851b021a0ef428e8419049214541218523033e0ab40d882b5037e07141648519048e114422d840b0812141428b823304520b2c11e825b038e04b40e081350a1a04f40d08145053a05340c78273030a05540bd827b02e2059a28cc0010016000c0078007002600141b2836707a20dcc1b883c7004e087c11082250226093c08a8253022e00fc10181f103ae146c085810d05da0ef428e8419073a092416685150486148c16282c303820b2c15b81d50a2606cc0ec823d055e078c0d082a5053a08fc0c7818502f605c40b385190242095c11385210602043c23c851f05ce040a28cc003001e0e9c11881270a3204b40aa813504e604f40a681448a4700040058003001e0d941b3837306e20e9c1e3821f044208941188113049e045412981170a4605940b78179030606340cb829b031e08f40c2836d02f6089c0b8825702ce04840938519025a055409a8273027a05340a245158002002c00480150006003c003801306ca0d9c1b4836b079e0f4c1b98371074e087c11082250462044c127811504a6045c08d811f0a3604341de851d083209242278459081e0fd41f983f70a0a091c11982290482096c0968135027a05140a6827302aa09ec0b3817102f606140c781970a2a067c16082ad037a06dc0d8451b8212041a28ac003001e0f1c16482cb0a2e0b0c11e81bf053a06e40d081b3055d14160048015007e07c40ea82d305ae092c21a824c8a2f002400a803f086210cc125824d05ae0b4228ec0010016000c007800700260014008836506ce0da41b583cf07a20f4c1b98371074e0ddc00b821f044208941188113049e) (ReplayFast.packedGroup 0 0x10016000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x100202000000000009202004101000080001000020400000041010260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100202000000000009202004101000080001000020400000041010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x330425)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x200000000000000000000000000000002000000000000000000000 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b03ed)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
      exact peel_all [17,145] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      by_cases h_106 : (∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1)
      ·
        have b106 : plus l z d 106 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 106 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 41 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_106)
        by_cases h_42 : (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1)
        ·
          have b42 : plus l z d 42 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 41 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_42)
          exact peel_all [85,213] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b42,b106]) rfl
        ·
          have b42 : plus l z d 42 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 41 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_42) (eq.mp a))
          exact peel_all [5,6,9,16,24,30,58,65,84,103,120,128,134,145,153,156,159,205,213,224] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b29,b32,b42,b51,b60,b64,b67,b72,b76,b78,b79,b102,b106,b112]) rfl
      ·
        have b106 : plus l z d 106 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 106 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 41 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_106) (eq.mp a))
        by_cases h_42 : (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1)
        ·
          have b42 : plus l z d 42 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 41 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_42)
          exact peel_all [5,6,9,16,24,30,58,65,85,103,120,128,134,145,153,156,159,205,212,224] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b29,b32,b42,b51,b60,b64,b67,b72,b76,b78,b79,b102,b106,b112]) rfl
        ·
          have b42 : plus l z d 42 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 41 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_42) (eq.mp a))
          exact peel_all [5,6,9,58,65,84,103,128,134,156,159,212,224] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b29,b32,b42,b51,b64,b67,b78,b79,b106,b112]) rfl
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
      by_cases h_74 : (∃ i,(z i).2.val=9 ∧ (z i).1≠(z 0).1)
      ·
        have b74 : plus l z d 74 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 74 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 9 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_74)
        by_cases h_10 : (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1)
        ·
          have b10 : plus l z d 10 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 9 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_10)
          exact peel_all [5,9,21] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b10]) rfl
        ·
          have b10 : plus l z d 10 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 9 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_10) (eq.mp a))
          exact peel_all [5,6,9,17,20,24,30,58,65,103,120,128,134,144,149,153,156,159,205,224] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b10,b12,b15,b29,b32,b51,b60,b64,b67,b72,b74,b76,b78,b79,b102,b112]) rfl
      ·
        have b74 : plus l z d 74 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 74 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 9 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_74) (eq.mp a))
        by_cases h_10 : (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1)
        ·
          have b10 : plus l z d 10 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 9 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_10)
          exact peel_all [5,9,21] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b10]) rfl
        ·
          have b10 : plus l z d 10 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 10 = true ↔ (∃ i,(z i).2.val=9 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 9 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_10) (eq.mp a))
          exact peel_all [5,6,9,17,20,24,30,58,65,103,120,128,134,148,153,156,159,205,224] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b10,b12,b15,b29,b32,b51,b60,b64,b67,b74,b76,b78,b79,b102,b112]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      exact peel_all [5,6,9,16,58,65,103,120,128,134,144,153,156,159,205,224] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b29,b32,b51,b60,b64,b67,b72,b76,b78,b79,b102,b112]) rfl
