import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 138003676356763)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 56628540203047))) (.fork (.fork (leaf 57842559) (leaf 72022508068867)) (.fork (leaf 130303738880045) (leaf 4506053)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 118209782161559) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 4587997)) (.fork (leaf 53418339) (leaf 68727329300533))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 97318524526761) (leaf 136903762043033))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 9328181252)))) (.fork (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4588023) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121510599237829) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 41233498071043) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 434381398715)))) (.fork (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 141304358904001) (leaf 87421576536091))) (.fork (.fork (leaf 59930162339885) (leaf 141303956250857)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 54225993848) (leaf 135804115935383)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 772530199529286403885239697432)) (.fork (leaf 440421933773) (leaf 138005018599635))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 99509627953189) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 114908697043081) (leaf 54860307)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))))) :=
  ⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 57731273482311))) (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 69825498701911)))) (.fork (.fork (leaf 601) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (.fork (leaf 467537224469) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 673))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571533) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055))) (.fork (.fork (leaf 53598585) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 69826438094895) (leaf 4243787)) (.fork (leaf 141304358510783) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 58384681))) (.fork (.fork (leaf 65426915254295) (leaf 4489723)) (.fork (leaf 51809779796) (leaf 56630687899719))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588005) (.fork (leaf 55450203) (leaf 42334217805837))) (.fork (.fork (leaf 42145980485) (leaf 435992208065)) (.fork (leaf 822053845287203943693542834244) (leaf 57285435)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 62125695672337) (leaf 16079800114231795843))) (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 106115691307167) (leaf 124801751244899))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54352341) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))) (.fork (.fork (leaf 15976165094388424707) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 4407775)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 139104664330421) (leaf 4571523))) (.fork (.fork (leaf 52228882915343) (leaf 4440523)) (.fork (leaf 4538779) (leaf 48453926946))))) :=
  ⟨⟨⟨(monoC true 9 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 58384741)) (.fork (leaf 4571561) (leaf 139105067229307)))) (.fork (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 138003407790235) (leaf 4374815))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 49 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 44964896879))) (.fork (.fork (leaf 4588021) (leaf 4440533)) (.fork (leaf 4587973) (leaf 66527500754985)))) (.fork (.fork (leaf 55614063) (.fork (leaf 31339772813353) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 56548065) (leaf 7194383321030331514884)))) (.fork (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 1178595087991454503741959667804)) (.fork (leaf 53205321) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 124802288099427) (leaf 444985893593))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 132506789404841))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 55528894341157) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 57662313)) (.fork (leaf 4530727) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 140203907735727) (leaf 4440475)) (.fork (leaf 464852542219) (leaf 99515801968661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453))) (.fork (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)) (.fork (leaf 53332689936415) (leaf 53008689))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 41 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 141304358969569) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 4325729) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 124805644050563) (leaf 58022805))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96214716899371) (.fork (leaf 4211071) (leaf 66527500738601))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 69827109511271)))) (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (.fork (leaf 132503030833297) (leaf 136904298930329)) (.fork (leaf 4432411) (leaf 120406926319643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 72020360519683) (leaf 1158785629363652716749034520660)) (.fork (leaf 4424133) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 95117218521101)) (.fork (leaf 631) (leaf 110511187435657))) (.fork (.fork (leaf 437334549187) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031))))) :=
  ⟨⟨⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 105015642808479) (leaf 124801482776611)))) (.fork (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 85214097530891))) (.fork (.fork (leaf 16079734143533146123) (leaf 132506789388457)) (.fork (leaf 458543538941) (leaf 655))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 58384761) (leaf 4555177))))) :=
  ⟨⟨⟨(monoC true 7 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 138003407855771)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 85214231748619) (leaf 4506055)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 458812007165) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 665) (leaf 4440461)) (.fork (leaf 473846227747) (leaf 72022508199939)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))))) :=
  ⟨⟨⟨(incC true 18 37 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 80823433846787))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 80814775779332) (leaf 54532587)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 4424165) (leaf 55401045))))) :=
  ⟨⟨⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 434515632827) (leaf 4309361)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358985975) (.fork (leaf 4325759) (leaf 62129453998121))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 4456887) (leaf 645)))) (.fork (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 66528440279095))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 129208120270947)) (.fork (leaf 114909770817677) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 136905775440087) (leaf 58006419))) (.fork (.fork (leaf 4440573) (leaf 1084509830362490931464203714614)) (.fork (leaf 53332690018385) (leaf 639)))) (.fork (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 53332555767885) (leaf 4456961))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)) (.fork (leaf 4292939) (leaf 4440557))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 114908697059469) (leaf 4276521)) (.fork (leaf 58384685) (leaf 130304007577645)))) (.fork (.fork (leaf 4522491) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910))) (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 436126442177) (leaf 822024830477183337389646970892))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 445254361817) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 140204578889919))) (.fork (.fork (leaf 85214231765019) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (leaf 802244386511814691661852196868) (.fork (leaf 4555235) (leaf 4571537))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 96218475782191)) (.fork (leaf 53332287332425) (leaf 85218258313243))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 4505997) (leaf 54122937)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 118211393167559) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 53582199))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 136903762026697)) (.fork (leaf 89620063739907) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 16476099295160590435) (leaf 87421577486363)) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (.fork (leaf 54680061) (leaf 132505178595473)) (.fork (leaf 4301323) (leaf 58384669))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 435857973953) (leaf 4391281)))) (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 15976151900248694787)) (.fork (leaf 136904835915977) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 4325689) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 69826975162423)) (.fork (leaf 136905641074869) (leaf 472369652513))))) :=
  ⟨⟨⟨(monoC true 9 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 38655893521) (leaf 4538755))) (.fork (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232)) (.fork (leaf 54431396159491) (leaf 127008828055651)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 117110136316053) (leaf 452771472107))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel)),⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 66526963769417) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681))) (.fork (.fork (leaf 96217938927759) (leaf 62128917192783)) (.fork (leaf 124805778268291) (leaf 475322802985))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 57731139051561))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 66524279119913) (leaf 138005152948451)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 102814740209691))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 4374825) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 72022508003331)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 110512261177481))))) :=
  ⟨⟨⟨(monoC true 22 7 (by decide)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53401953) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 54483429) (leaf 931005867666333557036501631032)) (.fork (leaf 62128917192721) (leaf 4522487))))) :=
  ⟨⟨⟨(monoC true 4 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 131403384971311))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (leaf 44025258081) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 451160662759) (leaf 139105066262651))))) :=
  ⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573)) (.fork (leaf 463107498759) (leaf 734096635537178628))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 51272843340)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 26941055115281))))) :=
  ⟨⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120406925860891) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 54319569)))) (.fork (.fork (leaf 4456911) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 4456855) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 1183547452611514839356069363806)) (.fork (leaf 440556167885) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 133606166782051) (leaf 54893079))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 50467438656)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 432904823479) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (leaf 4292961) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 136905775440055) (leaf 4571565)) (.fork (leaf 4465183) (leaf 96210421899279))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 4555249)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 4407683) (leaf 16476112489837125755))) (.fork (.fork (leaf 102814740275227) (leaf 56695539)) (.fork (leaf 127008962797667) (leaf 54712833))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 72019286777859) (leaf 95118829920301))) (.fork (.fork (leaf 4555259) (leaf 1158785629216065251710269030484)) (.fork (leaf 100615985504407) (leaf 42280214599)))) (.fork (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 53332555735117))) (.fork (.fork (leaf 138004750229731) (leaf 4522393)) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 85214097530899))) (.fork (.fork (leaf 16084238292916330507) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 101717107974297)))) (.fork (.fork (leaf 43891023967) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 708149458509379421723259224078)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40266702889) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 66526963769429) (leaf 136904835670185)))) (.fork (.fork (leaf 88520954912905) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 4538765) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645))))) :=
  ⟨⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 66528037642341))) (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 66524279136309) (leaf 4489713)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 61029808201775))) (.fork (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827)) (.fork (leaf 127008827564131) (leaf 46574649350))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 121510330671253) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060)))) (.fork (.fork (leaf 53221707) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (.fork (leaf 16084304263614980227) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 2163392811492445440261135065858036871672676356))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 53331750395921) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 96211495673871) (leaf 15971647750865510403)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 139104664461493))))) :=
  ⟨⟨⟨(incC true 9 19 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 4243781) (leaf 4440501))) (.fork (.fork (leaf 53025075) (leaf 4260209)) (.fork (leaf 141304358904033) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936)) (.fork (leaf 106115557138605) (leaf 69823216607263))) (.fork (.fork (leaf 443777786579) (leaf 66528440164409)) (.fork (leaf 124806046703747) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4555261) (leaf 643))) (.fork (.fork (leaf 69827109511223) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 99509896421429) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 54499815)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 135804116066455))) (.fork (.fork (leaf 48933166964745) (leaf 136904835899561)) (.fork (leaf 458677773053) (leaf 106115288703129))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 55531042086981) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 46734412128261) (leaf 4440547)) (.fork (leaf 4489617) (leaf 138003676356763)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 56628540203047))) (.fork (.fork (leaf 57842559) (leaf 72022508068867)) (.fork (leaf 130303738880045) (leaf 4506053)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 118209782161559) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 4587997)) (.fork (leaf 53418339) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 97318524526761) (leaf 136903762043033))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)) (.fork (leaf 139104396091565) (leaf 9328181252)))) (.fork (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4588023) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) (.fork (.fork (.fork (leaf 121510599237829) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 41233498071043) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 434381398715)))) (.fork (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 141304358904001) (leaf 87421576536091))) (.fork (.fork (leaf 59930162339885) (leaf 141303956250857)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 54225993848) (leaf 135804115935383)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 772530199529286403885239697432)) (.fork (leaf 440421933773) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 99509627953189) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 114908697043081) (leaf 54860307)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 57731273482311))) (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 69825498701911)))) (.fork (.fork (leaf 601) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (.fork (leaf 467537224469) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 673))))) (.fork (.fork (.fork (leaf 4571533) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055))) (.fork (.fork (leaf 53598585) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (.fork (leaf 69826438094895) (leaf 4243787)) (.fork (leaf 141304358510783) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 58384681))) (.fork (.fork (leaf 65426915254295) (leaf 4489723)) (.fork (leaf 51809779796) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 4588005) (.fork (leaf 55450203) (leaf 42334217805837))) (.fork (.fork (leaf 42145980485) (leaf 435992208065)) (.fork (leaf 822053845287203943693542834244) (leaf 57285435)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 62125695672337) (leaf 16079800114231795843))) (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 106115691307167) (leaf 124801751244899)))))) (.fork (.fork (.fork (.fork (leaf 54352341) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))) (.fork (.fork (leaf 15976165094388424707) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 4407775)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 139104664330421) (leaf 4571523))) (.fork (.fork (leaf 52228882915343) (leaf 4440523)) (.fork (leaf 4538779) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 450892194535) (leaf 58384741)) (.fork (leaf 4571561) (leaf 139105067229307)))) (.fork (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 138003407790235) (leaf 4374815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 44964896879))) (.fork (.fork (leaf 4588021) (leaf 4440533)) (.fork (leaf 4587973) (leaf 66527500754985)))) (.fork (.fork (leaf 55614063) (.fork (leaf 31339772813353) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 56548065) (leaf 7194383321030331514884)))) (.fork (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 623) (leaf 1178595087991454503741959667804)) (.fork (leaf 53205321) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 124802288099427) (leaf 444985893593))))) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 132506789404841))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 55528894341157) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 57662313)) (.fork (leaf 4530727) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 140203907735727) (leaf 4440475)) (.fork (leaf 464852542219) (leaf 99515801968661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 95115071037453))) (.fork (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100)) (.fork (leaf 53332689936415) (leaf 53008689))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 141304358969569) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 4325729) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 124805644050563) (leaf 58022805)))))) (.fork (.fork (.fork (.fork (leaf 96214716899371) (.fork (leaf 4211071) (leaf 66527500738601))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 69827109511271)))) (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (.fork (leaf 132503030833297) (leaf 136904298930329)) (.fork (leaf 4432411) (leaf 120406926319643))))) (.fork (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 72020360519683) (leaf 1158785629363652716749034520660)) (.fork (leaf 4424133) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 95117218521101)) (.fork (leaf 631) (leaf 110511187435657))) (.fork (.fork (leaf 437334549187) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 105015642808479) (leaf 124801482776611)))) (.fork (.fork (leaf 4473335) (.fork (leaf 58399683) (leaf 85214097530891))) (.fork (.fork (leaf 16079734143533146123) (leaf 132506789388457)) (.fork (leaf 458543538941) (leaf 655))))) (.fork (.fork (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 58384761) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 138003407855771)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 85214231748619) (leaf 4506055)) (.fork (leaf 16079778123998781467) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 458812007165) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 665) (leaf 4440461)) (.fork (leaf 473846227747) (leaf 72022508199939)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 80823433846787))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 80814775779332) (leaf 54532587)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 4424165) (leaf 55401045))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 434515632827) (leaf 4309361)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 99517413531813) (leaf 58186665)))))) (.fork (.fork (.fork (.fork (leaf 141304358985975) (.fork (leaf 4325759) (leaf 62129453998121))) (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 4456887) (leaf 645)))) (.fork (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 66528440279095))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 129208120270947)) (.fork (leaf 114909770817677) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 136905775440087) (leaf 58006419))) (.fork (.fork (leaf 4440573) (leaf 1084509830362490931464203714614)) (.fork (leaf 53332690018385) (leaf 639)))) (.fork (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 53332555767885) (leaf 4456961))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)) (.fork (leaf 4292939) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 114908697059469) (leaf 4276521)) (.fork (leaf 58384685) (leaf 130304007577645)))) (.fork (.fork (leaf 4522491) (.fork (leaf 1158785629363639204299945443412) (leaf 51944013910))) (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 436126442177) (leaf 822024830477183337389646970892))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 4473241) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 445254361817) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 140204578889919))) (.fork (.fork (leaf 85214231765019) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 653) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 99513654485013) (leaf 4596271)))) (.fork (.fork (leaf 4571547) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (leaf 802244386511814691661852196868) (.fork (leaf 4555235) (leaf 4571537))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 96218475782191)) (.fork (leaf 53332287332425) (leaf 85218258313243)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 4505997) (leaf 54122937)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 118211393167559) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 53582199))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 136903762026697)) (.fork (leaf 89620063739907) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 16476099295160590435) (leaf 87421577486363)) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (.fork (leaf 54680061) (leaf 132505178595473)) (.fork (leaf 4301323) (leaf 58384669))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 435857973953) (leaf 4391281)))) (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433))))) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 15976151900248694787)) (.fork (leaf 136904835915977) (leaf 55827081)))) (.fork (.fork (leaf 43488321625) (.fork (leaf 4325689) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 69826975162423)) (.fork (leaf 136905641074869) (leaf 472369652513)))))) (.fork (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 38655893521) (leaf 4538755))) (.fork (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232)) (.fork (leaf 54431396159491) (leaf 127008828055651)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 4276563) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 117110136316053) (leaf 452771472107))))) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 66526963769417) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681))) (.fork (.fork (leaf 96217938927759) (leaf 62128917192783)) (.fork (leaf 124805778268291) (leaf 475322802985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 57731139051561))) (.fork (.fork (leaf 55777923) (leaf 43085619283)) (.fork (leaf 66524279119913) (leaf 138005152948451)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 102814740209691))))) (.fork (.fork (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 4374825) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 72022508003331)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 4440517) (leaf 66528037642343)) (.fork (leaf 42414448713) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 53401953) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 4571545)))) (.fork (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 54483429) (leaf 931005867666333557036501631032)) (.fork (leaf 62128917192721) (leaf 4522487))))) (.fork (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 131403384971311))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (leaf 44025258081) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 451160662759) (leaf 139105066262651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 64328208916533) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573)) (.fork (leaf 463107498759) (leaf 734096635537178628))))) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 51272843340)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 26941055115281)))))) (.fork (.fork (.fork (.fork (leaf 120406925860891) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 54319569)))) (.fork (.fork (leaf 4456911) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190))))) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 4456855) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 1183547452611514839356069363806)) (.fork (leaf 440556167885) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 133606166782051) (leaf 54893079))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 50467438656)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 432904823479) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903))))) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (leaf 4292961) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 136905775440055) (leaf 4571565)) (.fork (leaf 4465183) (leaf 96210421899279)))))) (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 4555249)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 4407683) (leaf 16476112489837125755))) (.fork (.fork (leaf 102814740275227) (leaf 56695539)) (.fork (leaf 127008962797667) (leaf 54712833))))) (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 72019286777859) (leaf 95118829920301))) (.fork (.fork (leaf 4555259) (leaf 1158785629216065251710269030484)) (.fork (leaf 100615985504407) (leaf 42280214599)))) (.fork (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 53332555735117))) (.fork (.fork (leaf 138004750229731) (leaf 4522393)) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 85214097530899))) (.fork (.fork (leaf 16084238292916330507) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 101717107974297)))) (.fork (.fork (leaf 43891023967) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 708149458509379421723259224078)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185)))))) (.fork (.fork (.fork (.fork (leaf 40266702889) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 57072417)) (.fork (leaf 66526963769429) (leaf 136904835670185)))) (.fork (.fork (leaf 88520954912905) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 4538765) (leaf 57990033)) (.fork (leaf 76424849481731) (leaf 4489645))))) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4522453) (leaf 66528037642341))) (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 66524279136309) (leaf 4489713)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 61029808201775))) (.fork (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827)) (.fork (leaf 127008827564131) (leaf 46574649350)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 121510330671253) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060)))) (.fork (.fork (leaf 53221707) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (.fork (leaf 16084304263614980227) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 2163392811492445440261135065858036871672676356))))) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 53331750395921) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 140204578889967)) (.fork (leaf 96211495673871) (leaf 15971647750865510403)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 133606435217507)))) (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 58384737) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 4243781) (leaf 4440501))) (.fork (.fork (leaf 53025075) (leaf 4260209)) (.fork (leaf 141304358904033) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936)) (.fork (leaf 106115557138605) (leaf 69823216607263))) (.fork (.fork (leaf 443777786579) (leaf 66528440164409)) (.fork (leaf 124806046703747) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4555261) (leaf 643))) (.fork (.fork (leaf 69827109511223) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (leaf 99509896421429) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 72020360585219) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 54499815)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 135804116066455))) (.fork (.fork (leaf 48933166964745) (leaf 136904835899561)) (.fork (leaf 458677773053) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 33538661785629))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 55531042086981) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,120139825651606370488345,64115552530061638333824441094177,7965368878803558280140263460,8151543455024211173045014571,7150500046082505088912561639470,14183886583664689,4375831219882743396348123581688664133704,7824188272165554867971133526,3961659608259595000986059673688,7850784640197076709814669401,14383355602767962,127596536630518583393,24056914305658166284388,116292382422731106390117,8451416384296620163979120744,8448998237509485726276882539,8451416384296690532723298413,559878120757257931113495510918467725,147384471707,8212023098997335974059544740,8151540208397254200163930277,3822993396831870252159535780006,4476666848432160529054060122280,4476666847251496850742610890921,4476647504438383016675815592106,36775956651,38923702444,40534511789,45366939822,49125494959,51273240752,52884050097,53420986546,53957922995,54494859444,55568732341,56105668790,56642605239,57179541688,58253414585,59327287482,59864223931,60401160380,62548906173,64159715518,64696651967,66307461312,66844397761,8653571245969781760964746436682851122103324866,7933077041249420916337774787,1901354979525,1907260625094,127989809984170758344,15624128417435859,15575371702440148,1038482444534174224814295,8451416384314775299976958195,303476245283290184458277112,7824191961514369609881456889,14334971185565947,294730552366121048411976236014024314049123160322,120541450500,146312696070,150605435143,148996395272,145238757643,147384996108,149531693325,7824196683880852479526670606,7962944238762509896675856658,64115557366208791591405985304852,133426352406,114098213143,4375831219882743396348123581688664133914,118260847290719539484,1200341533860421441271563722594016331220651531157606691,121467608145554379049,117432083801528930611,300707184747099823949020771584154002282986443082,1344012992422486294958008871585589908982561201649193302,244597424051107799771622916636940865880,252573684006177816238196290913606439257,8153984033592630577723019612,4482700129461215894136961126892461298014,8560440773122258826367439203,63878578895476778484060454490469,148461097318,146850484583,150606221672,1840079802729,959924146214113622600290667,3644632100508856551023087980912,328339924373105307060460657119346495857,15324652449206645,1797660381560,1803565961593,15320253865824634,1031704150026294503215485,1798198038914,1798735696264,311057201673539447808240220712296157578,150605697419,148997968268,126769088193474859406,1846523040144,1852427899282,121503641340619854227,1834710438292,15223485031092640,14682453367886242,14682447462109605,281811021314183953288591506789509632422,337644682622688423273093138116352283047,121467801659600867752,15474204284391849,15421421283807658,148459786672,123125328636371276209,15131114779873714,69235813989854400959545846600116,126764729727234609589,38682501290526603175637321275183071092642235,4721985020816235739213540194724495856063,32129357318943664109058115315831232,3268289863133344097525284803009,70581075010332554258768285503941,1051739546661867618931145,567179788214572678761046820105851345,147386044882,122688934356,123954087878666981847,15025548778312152,15175076990783961,8536047980341835442569941478,3486193907448872446047302980071,148458738152,69927305056287634861903425376746,311059716959742275538589418610991174124,14928779943711213,122296565148254540270,135573836272,127161046494980149746,1051739115552189626388979,40323728131240761338138923950674420,8398524109233535368553402869,8345329897430965788102201846,36097637999235374606373200584774689826640375,126372767029025149432,36576764876456026457340742358688041430782457,4721979650988901064767767952594752573951]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 329030220031503213219020272932852345308041536777904359338869734308897767658472764055634980385712169491255757805443168058684917857456303170901990552525645965775920827874388131129286856290564479797892375123699398295080299994955352977720226416151873500011070800842995246542001388457794274433642553767831607211485228332347329848906647552391116748206558859624828102198396223647942587377757753650708741342194332697659513839024734324901255098904201177308351804038897111587564609395521023099357089659582832811528233381326552470587815077005573934423562659088674641456324861583970990845248685562774705626660907043865787668679681852617577401262770463934925348205286036101139365808576925782318731970025761300258729470684586950047308489008798103075649137497752784909195945327922155142331232131246144814351432047051219521530939493670630649112310490203334458304803881225882026687498440709142309758053973579494989980613555727589760022523449218416655763679054868371359035772475840915456074324211819198394891485715780320167419781430297056949128844590279793880472856284783674957085326808116797270744324091227270825499796083856843257718887302926173050671689276363923957811405249129912229848592445541063074508034373875360387015904349415256163864151971076602061806125134230570670084334038332454162712754351252179069582080057708668086972823629042982158797412908437851680517024020622266032597233802420734937371504644854492678895478761647253289420751275827782975917795498291595732107127488040733570374506340751016702827283164909523886889836233254633934948777403314694821193967834730082240620175097323378440441735156937041039337333136950366070384881644496887679503533002932274134306802365297919427911511612587315550325886423082620181469386188218134788657505316281545522615481945128039134122536009093738947343272655787259730100020093533928816653025936843728027307973966023077471386461337711595368945047964983596758648960006209447581070066841134012306469785203229139829328451387382577487429638384815192527504045170915057675605179627945766724833052299827118776059838858548521799863572383105299210212112847141001879925772305801655230372622805012901942292022772992354179991610413936886584140131177856180954340308988203114228721197229581574863796492369036636657688384163709142514494556842546807431027907916491266490127079779321228362881339885884367112968638106615662727146229037889778332998012303133496108252695182654997673139760516906939661858810079729801703135733669013260938065740759452000194427201581330232182425605045805849680235175669205540071814067497966703784569342742358386296332959008383509917764643255709578129163790950483289918165224141839471770332608720875472708022193218091855844017337602153809190052508017204336619768780182828602941552828691075645503679968134805225124288704991446381807027413425569221448061474069643144335143929956711278686047506269242836890308834586034416962056216865735148649044057052147031475560720674868444114992420414938763539351301111086033451559776498358514277679021018293643087537547832734927157197547204804006344014796041079809593800846076916000723288571509315660677557841160755441899557120431165140961220266426387513904998820743321897467915761838795186187650726095673718449812465853675104492204032211535107062141134977394669086129764399078755226225373086157784067504663254717198468503722642640065715663318074302935159041940652079444203509767508507638626699831008715878656650371715847883446592858756084137513700968156241726918)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [38682441475266792854423040603865357403099651,128386126751916298774,8451413137669663191098036761,45110495644783211040979675639321114,1041729071504341245628959,121503834854666342945,126764681347112178210,123918058929422537252,4971874301383395579727426818597,124314230557874655782,8451413137669733559842214440,244591987919667144500475095206665294382,121936281575574475311,150607008304,127161042247548441137,3367337155829698736964179202610,68800059097207241285037682954804,88066000728069408861265608118170708138271052141117,303082807363423605350829432214898610751,69235813985132034476676201386564,8533844405090736984523903560,1870148244041,15122317612913226,70581075010332608579074835452496,15623750214062675,271179793743935201531046476141237637723,145237971549,14981562944295518,35536663516926800410117125085893215,120674974606304744033,69235813991036703948119510979174,4736615763168766612058005986942802563688,133427139178,297762730898501753850008625134205669996,135576195693,69235815202176403069772645077615,69235818830280045900932190638706,147387617918,1640342680438055076663058560496212151691036821623902852,14590089022247557,303082401606292808860307489078749958791,297767761025218769955777777254577214090,15623756119839371,121900248380509000332,4446932103659464068746516370062,334986226591506927531424716490396045969,148457951898,127596536656289436327,249914985150582943811691784691282252457,293780778044178915242680225808286139455776068275,36696158793493419170876708116456542541288117,1038482426519775446143700,297762730957926503398663511738679300821,244597423605445758851427121000583959254,24015571421208787734643801228251866,1798197318363,1804102898396,122296560900822831837,14179337922351866,34400759437766595860423767918940947,1845984662293,1038482372476579113145110,1614323379843377491646106243863,196739374185455023465907422772568724248,1845986104089,1857798705946,140938351391,128948259919711522189964892097430557473,42269611266746657269405941041074979,117432079554097222436,271180036934751020713509114522490377003,244597423456874819511891398246761239340,1031694024579704590013231,133425566512,1363491271099000420257887659295835190708972992904364687351714623,300707315805657219689879528974253593180221051712,2308641085631612934034811810755975228691268,36843219267795362675362925625846749074658132,244597423595527730689330853911855600469,35977519652940279113686502252158335928341336,35977477782177074272854207024408878903300954,30506011840789485154589468643824477,64987088914530452388051322770270,8451637450077511537241461602,14836409692427107,8207659807779973084289296443001086775107261287,69927251863552292394157164565353,4833217762395335503453115126634,35977503702204329694696027406473612564206448,7879807271583125421563155320,4991683760158820886944415486841,11614021588820794455388784790709519785223405855914830154197580747655,25151445798269497118827035401327502,187405197771243785835090835,300704310041664075860881432995470418705136063380,111273696887646718104470,528804518394070457667256118086308763,7882216121157062776634577823,7991019444922379402358133668,14183886561088426,7882216121156992407890400181,35977477782177123794096870571864961004442554,302755766263066022452194426287439994386099835838,7824279177720350108641498049,128386078372599272387,35977477782177203022259384836202554548392906,302755766263066671489301743140893560698140988367,69236451098485560043946663580644,8183255918123063861530694631,8156659550091542019687158760,36946601963167907016801439681236707003438059,37066381356324077355940547543052689413870572,37186160749480247695079655404868671824303085,37305940142636418034218763266684654234735598,37545498928948758712496978990316619055600624,110094114126036355355633,300704440710092973501251402931319672504129262579,15276268031677428,300617976325775596046409939672764076015472448508,36217413404707557590764689735169491396039679]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 141418002339934369877288581572419049419739610770196273544436364137170052256242864864126769034470794675119208747460422826927217448109494451924661041127154088073103114424708143002149775034525932625422516419169851943385828296491348432884472994260953234945869697791323938745740196000561784242738180669211113929174975126305820989492279594083996344652830988056579571838096659094024948497845835102831395439171802323067550305794691105334614722627677041566924134752074179670713294403022371903617852862527486761143760173332653277977054421650404247621521535864621070693435468957848013905608977455041818876415732445289636429214681121520248391144989048914159290510580798587357897042446598120136813896014155627607876566032436953456670371580732755792132171350840264152051175028955073014172200556932640448133261532452616436276251563907453953251213937161698656792352383828276194473568793933393989498547966661979024897071048977628903587313849208856983440696894110284513354672215685040827848596506301692185146460312650703826631424637658705032167267326014747081076054869092264844564642210395770139134626685790234309470310001807135778142979274460783449496060825037837072350562277376492761048569483927997179058128356229120713529370707570565304648214587440076770401022880809905029373108471036134816157833133514809007682951986833911844619420175976575226806471282445468070386553425815298579345098320134172222689239907216824422009885150970279885107323552417008982343629401348952039507766805534432328350049357833019908056753266652730142445154058245170518086688854459002849344775115230704700443862167108292546025204725662066350030925738126924837474836973513850031899815664703640015384521653219890748815101447654848342128975507242121506492335971683973874851285180362069670236380212168936050076482310644136326762229114106316232309592512222568157718213501092493236976095842676284098338794038760817350753235575989610797478505193300855633748696553861944759044206658993117874267191271622014264977981884333764405757345749865385710940111554929679366339785197372753669415390113483202546859905162867214654121645305088662351709271583057284362227013545406604591041906453939115385190832869576161054949244111922852655660492892223226769216244688121609952700160479926943284600064600113799975803138205506151983809024728837004369200309573056633142963216927394257814186661262717126246675278328061565650780933559285566678722665756641222321310409147791401035358401125702791695618844502548205792279895819580216966433701970275482821210713115895450838523995930726972178241839622917373878862284012811528226053514922347432430196691594012857461301652894217253339055411637344042958938089786279673715074652947043871670705643430016794618493817954842749058931802480921563246022775488528317438150535810442338879677779218451392547854246226305632384809924218946591245752533520400378094371825966858300394437987599439990893374859586897853135636326981814817949592027364403897420140375121155955270292224811989080749364738326869109356438268676771560287224887160618584022928646356704082463602159169321372129883226073345698921574533725354267564948620412749773968396431228214070243394452907068543031972724818226832604040839186678991234566817382959717776390343855480579778117740995018700630976797281708438933207173497039861730773103237547582842410703988163958020653504195191504545149900258493466106946130005202623932212427541710504)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4575714142308998702820921644054,5358039045545741793034449818648,124314375698778887195,147385455645,302756109268357790830272689012403321762679460922,4338039321449963725856814863419,4337971620718603565688125330492,274454940333379726998606915,148459983940,123918058931033347142,4912455596463784758257938601031,297767842154853557047076794422966359113,303467979844908465599124558,1535223380142029082566175331407,69235813991036703948121926898768,8451637449356935600889205841,150883199098559647361244460374883931218,38682441475266792854423040459743572257477715,36347989608005851935649620457165908,4199311454362698736779508880469,2931588308253025844315112641623,29857420400348812579478538015904856,27585869709377320450984302746440795,30506536735829361033118351235912796,40891873363221060489675868710016094,37970849813664483375029323816408159,37971156855437289494456716139041888,34400759437766595860423767918646369,244591987919674399236038446894653281378,36997363477330665144080504037938275,36997413008230420575052420924675172,24015403004543931401038843736167525,38782482959815263049639250856088680,297767842154857184562459473043582358633,38620193939783666787487944146785387,3961659608259324778411347678316,4912437462133768681051288769645,190092179422203101527254319251832902768,2693854246634682870958395888753,3644650234838908665829292250227,3248480404358026903089244673140,3486193907448908483640414966901,3486193907448872446047302980726,3644650234838872628229737813111,3644650234838908665822849799288,3307908780684086572791647114361,3723878398533908756916214699131,3486193907448908483642562450556,3486193907448908483642564023421,3486193907448908474844321944702,4991683760158784831759117456511,4991683760158820886948710454400,3723878398533908756920509666434,4516285765982939033117443495043,4516266421989107470946063881348,4516285765982939033116906624133,4635142517454610866996138087558,4635142516864261006841076126855,4991675297235325671585865274504,4635142517454556817199781778569,3406956072347351475513652417674,3961620920271913868842934473869,3961659608259595000986596545678,4575714140242945341170752361615,4912455596463820795857493038224,4912455596463820787054957565073,4912455596463820795857494086802,4912455596463820795851050587283,29856974738307892383682901658997908,146526066145070976717710275041220724235848904053909,200237143608161020100471015685572772423209382810774,10750244229500660261384961928487635270785045655,1762224018588,1774036620445,1810011362462,1810548298911,1834173502624,1881960846497,1894310384802,5486784809631421341623958738083,44785719597174923942692205560665252,44947978874004137306083783570953381,44461379309302662587322272380753062,44785977091124784314196519618745511,44786076203709068153779755927016616,44461557650050641426996599906440361,4736716620114328340358944851130610750634,578212002633638396551788109022762155,350930876540270651635100593584320812204,38803245693227757678421519636638503999542445,4736724327786593931330864671223300691118,350936555694264008684753275828303762607,146312172720,146312369329,146312959154,5397653126802873961831221793972,44217812128272677170821682524656822,44217990394058842542234905365320888,44218069622222537542325996582737082,44218049870799285927118155486926012,44218168734806821381909232891008190,7883151592712914041070687428,139865527493,139865724102,139865789639,139866051784,2836760639152245844196677129530331121489098,42269789607494636109080268566762700,138792113357,343625801717446971383782336996761867471,145239282896,150606681297,5556109451831402637018309694675,45515886342906384077954306606961877,45516064608692549449367529447625943,144159577304,147387552985,44542588175880964269109152603313371,148458935516,148459656413,148459721950,148460836063,148461032672,5476881289317138299424765744354,44867027501375695995801217406473444,44867086978116139380684467528078566,45029366006368604359283886634177767,45029346254945352744076045538366697,45029465118952888198867122942448875,140939728108,140939924717,140940973294,142014452975,547221897164575450549104420306556144,126332283006326478065,69235813992955435547764557419764,2496253717708709410418155040121138807886852172911862,2496253896114670998663140177242588267532260919579896,123125328637445149946,167569803097213855623963525823601804016071230807552416650494,36962998660951939142250800645802330245305601,127989809983096886530,8615846824533484254498002179,123125280256248845573,20317609429279788282795191865679612778745736579357185288,36843219267795729181776880734129774940722444,36843219267795768795858137866298572786439440,2512330503328291724885873278963192110571180550886674,554523564621892117937061686239761684,554523564621893003380777224298435862,2512330770937234107253350984645366300039293670888728,37202557447264359055945085551459665806038299,124710789224084608286,125539504332078912800,125539552713275217186,4586521565253371375722615702271308928293,127125013299914675495,127989761602974455080,118296880485785015596,121467801658526995758,119053577583770801456,119089610778836276530,120710959421247788339,298652494481416748686443928080225212308543083830,120711007801370219833,543652193074331871110774166021543227,20179921359580829014900610254749024507714541014202029373,36472992052585609469737219363277668569781569,3049092192575986951805936803254530428998979,2940201835161286643497656928876364601333061,2967424424514961720574726897470906058249544,2989202495997901782236382872346539223782731,3010980567480841843898038847222172389315918,3021869603222311874728866834659988972082513,116589481824094393683,4476666850645769824497083454805,4476666850645913948481252332887,4476665639506340921022762554713,281816538773390250736617320422144316763,368212706992155906232803714149001893213,362231181011123784804736582377740342624,961889436930902973355364,372865004977403111787967038859983099239,367548092994263448296351810618861720938,27422946905149826026989548906583405,304413576891686010984105447355374998896,38620203875945421084112486671422834,34401264526975211570229864595395956,34401264526975211570229864594412918,34400789154372610601545474997753208,40080557174451331428278888808519033,297767842154864438117377160818630595962,297767842154864438560189097180766672251,26773998937976510772478590708946300,26286993318060046824709804441834878,36835133924361464179372770690438528,40729594281769365617581106337092994,40729594281769217737377141439010179,32940752769725387986456499514873221,3049097510705073143356518418895975847990663,3005544026357473576047363135114132470994313,3049100169323353699370675084865398802060683,38803229741518084215638617454737763683702157,362234994638955640049776236956856423824,2967429742643968674291387691840130201851283,2967432401262328468139465179081774431311254,2836744687442572381413774947629590805648793,3021877579969678622293605116270857345144220,64571126554218657544724111562147,64571128972070332802779479938472,82946730465779178694720296834473579252637996520878,128285350109823019194969492106852177332,220668399459952862018772237913366631862,34400878286055439148925267734697399,2447661063330048512720323292452462393105861922887098,19721992341941682805469672339437155862404489917728134592,528804409455347000391673335494317509,69909253375505328485190044751305,8533844406189608695457748427,271177440578341782070598846770808886733,8262787652649976369115895246,69691375927705657841269740213712,29856826158901496777631729706243537,37212347222892514637212996701470864545584594,1051738321682768973370842,8424816769656296485252339164,568949567110239497726448377653204445,8478009210553279853588747744,528804597647620858738891322686543331,121467608145554380260,69909257002875334939249959605734,8615847119681389467405227495,68344497162750221343874805241322,38803229740869007490613434010052008860882411,547040583443329621169287440901182959,29856974733472189069246165476152817,317876058045839865010221306329915910777189340658,304718574845828485666727832220396377575205737971,308643162995477701283607655976557356484911011318,4691410829801876454813316981615292945918,4630386170382577016931941898640686388735]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 26595625254528291080368949966044803136949190583004512753916203493111082449134346367698560514978263171404457054059803067080750743000926474892776687245774931245436418714065238418857344034278084842135034378889317015315801940178795033481491274803351855937622224746441570506292134768384379064460971814067527949166369063347752844943018747268767084739181390553790974417135502163647579423855586886413218093737139017089590951769229033913148892138538876643319791392313283391625475533741797474308123788410404077892714017807407575332077190357863566473327597097028966182572605693534433703970398800328104658154910855637167485838037943319588088980179647816049168412853280163001722096535869364264321254798584216352681709598905779674274654729844716781997706128505005879289614008745770482228423667877049186468646202277087472982368060870363485962917240499533986842774431543595998123216116575105964265465072118696454705603498217146645961707670690376221792623085832746384039482642112481638607927718056695771016334699035995329563801942521033035401615131781540443337811570295545538946397152160029590936562602355657821884153478549962768067520837667364618472219147722793425112255446767844377213394780766265861268051769352773539212008994747546821766296522428937348063077609787880986624523107475398653748064365696601326259690960428606354811758770944464993885950427529394861602351152623980027458552536678490146034370152309890381845483446501404432510985139508697408295202477299960068595620576782820670983271853366817044023656692817924586380675996558786789762954105599704566894910851880957517413490035610534918070053988224911207665698581434371712477126963487969207188057433426967506913661544220923312071152171404788944863675305066840796396895385248961760901285503821422413020860035750185153126826628149723565883511030717091115202351331606726935441875938045720038978898419395836173423903145310781008292519197333553603843459126006093928289940617144015133703888198528336690077251640678949083741443482567212728641227095128076927916805602603157292942913818775778000780401014170080209663310805089577268592354646313537148171539841038714883442657462661604748640818305046905011499369670906778609947799942458509121378264122816560826816917019477089683895967032220460374221399107138091242468391462033274956612181550295919627127422226020386571298389309679202559674401096805030713589743869949640100970154380125505195142787499956528874514706375693862485779228688193416842469291327968890490681912082458686385043819110805321222356313540547698257660015579877952318807104842028496990323171000353037759177824363619676326165553855845287876536335317596226425601033849294611064244609779581757200007354044581602332357889454655790887569933520102213928481195923876918931547607387876174831173745476417794474733330152695620520079885227364582484855169060188249406192960563085987135988350860258394513737772484318267895723026341487246690796465609215678078677150881593894758692264164006316723434546742741926732333485209027847180047925375461439255708139007619151127892562209630324769881627060956635274737692906760212406976357965549973978575203992991219640881030840719378414175393382742567303664300268957566164646843951028663962047019881095869725883272977643896134117710722589924052764798886145199367094891508299846627521500007408146991205455575966302262408079754532327324971618228117335939187731933779094968703199369253174507990212247333796273140196646769183278072224256504899414959870125616253909299320329844733468225817411271875028663718349436852783787696499068467138579154268039427543943053907023005303213379513866084400720641454612854939569611465188464895408973049846581183159681724453075838678230752509631707240305393712064171936169750799719159335003937732265148201799653802092808815964023916796651407329070723933088512568518349895622373402399184595578590942957155629596924233871234433988)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [565232676908339335781865885956937234,300738741176666369423339237467443180826645337624,64551307423889227499460477687321,7965365632176601307259180571,298830867775897769261483725326940805672105776670,1508733727825489673610526866956994853286201789192541727,294727530659368134603441148294833071695683753505,1051739150345117590459939,8534839054684247048303482407,4393627411786530684024039495967235479084,28558900526089675608296515823441453,8533626586927744031986619950,70580908382810644895949970019889,20718694437262579516028829455318929003530262576285980216,40242687687381390667784776989447738,559878120758468183801602772959041088,1393962083591657975272665940582864705295938,294729615913700391439315981771896661810318775877,36472992052585668895694808339989382037313094,559878120776602071095822210579633735,3644632099475280368362979759688,281815159470450015470008697354968143433,2439314167962716772951626198374783740024394,34401432944848993723449451262187083,565394975812547989158280073147684430,44217574414771062262949809348253264,8424816769656296485252339282,8478009210553350222332925525,37676167357846399082466914839570418048800345,29856974723800044138097053927773787,22068053987224314990913578076608093,20718701016517636425802399649483792568309353641911883359,221990243905959997540595032722611050081,4333808419854371565697646094834919904868,528967173823801945143848164695053926,1041729107541934894618218,4736716620163874957330856627724289185388,1048517509358860717889133,69909257002875335211928843458159,294851344444254284913973807843464013389066507888,35988392737945799725526855393911429146973817,576495772315336434556851234006439546,8507248038050211569595913853,8507248038050141200851736191,38803245693227757678420338630653635521320577,29856826167367962137818616701556354,1051739150345126180394628,787004677630720081713821830563431272301624101212205863071162129372523107987,29856974723800044138110248872810132,124710692467061364375,124710595710038120088,10750244229500660261384961928487635275348448933,93546453385868145615297075396640019069253812491995,40242836263157024156127160406873820,1309861528508219086112880831505665932816460311896257952368137951,764385595246623956326304186840726791627698501838335053786489783746599950053,27585225986601521151303505958016760,401345111742752292301166714601189914954391507471407225386821396040518854652283670599431,307071221517524085315119916800511416096,4677450348870318467740678905837886707491,308768000409546273543840592496211931698878584619,69909260629505039838295317288750,1022704964880536455749199632923315111364646922606317301024022457182591161898223643355108185905,20721134416476183436778841307024583005347612656475936563,4692071856823952525224060317288225380156,297767842154853557047076814216054708029,297767842154857184562441458645072877374,578212478032840907416926284342531906,570911811031784087796875900380321603,38803245693227757678422257308210083428472646,368199765975164748620282482961357054984145864870696800,2967432401262328474184832146917868686907348,8524416261178747977311039584746808740376543042936634626472142070124878604007598872047121558970223587305157901617829873,570911811031785120832488057880516598,70990220054250549042047568479984667694415348653250373968403086982113672256485163158107583114513186466714769556185003694079]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3625407037577629943892159353847931626880722048496624119053021886628856918898392415953392494567522169921363469537892238025539442638495011969771225727490165902057553679316108823625232865101406741473482765030555136851970831786573381888784368224817758309572650638943581255760826945277072006430017740865942982109564308879170394479422424459474196098261433900951279646667102179921903258645937659256382127252390554701212202429735370684534065550320918227789079993048736928393853042108434679779632133103604824187224141467611629960437625558707938265280464963544865249089953178683331974766063105661344165710264318622040204763415197921236619910854955909037392988693873289179737538275021835065708599587899358877996216946564484288391947395372286893630112551219237398229788126504157875131356564155403162617717290913101190084705179229573293073322594749715029540924448580508012315396048402274636791146706455547113024535428958639152778707280388906981930316873029161685104776495762601963405080227171639358387497809839456121892702491950923177770920261950874051842534049984907385060060356670546533214022020596550371093765267788132345208385653285632242621248822546822087112765312675120520878031872604560373346487032288730065939082646483422563227279516755190796900989998161195291261997914321219861668057014864460554063988972423589764659720676536432500977037689700614532903881020864320878941155874284794147540302400698321325784459182653740359206981496181893768478791280299767473183662289130387082607330470489660847921193614929521109085940031287066998548975373274582204166045807858569062216531839605260207116649939665065702558243507603312231404887780204611404633389543306288349247692886810068825044823568895653937746072666162433294612194424112944147896938560492675065099462090282924176841163725032488813880895178393700225097713810316605445864888271374807034555299830706454238669239973035501973430856203203501748652483106482403451846474737628180611179153384635226964672912422884659273237380325278813975891294210676133811808399833966848113620499864832418139861852824150998322549507370957995308485221851999477345333262940858178266545043227109509225492080100150625405861782118619228723824164545017839894737517981439696442310352410636745611072801853803247834122900857189043656227344434892516102196581493140194639343517538722476899988498392704400481007936394306417032297257414746402977462657715590941007732003041984181867537731875238845073298870937513883654134458165576175283316031928889838408181818046137873981197090557214384785995473387210031799242288596101478480836394316131755039494385975261886305359462789460094148022522008566945217952181241392471674822531298747859919597892571988628253675155730481681282061029150689862676978362176085716513952995270886517613838514027137025447540529368797980975014304786426559836847834696089612743724251225941895966939163274420920534640720008178014119727298864291677106610716234701285849377995994114135997636509408719476928539147738813876171340373532833639727627685878095068302684515099966675648698028483746785597018357331935908598848842929517248825133060822409322536819724067597557170188)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [570911811031784087796805531636144138,28558900518836120726619956614010920,29856974740725743986883362989512745,28558900518836120690591159595046957,2603980011265027247874289103612081790124677924919348,297762730888598233683335595109912680527,4736714105253993813023297030399788980304,11419114134967865321017102849302295969125112031,38803229740544459223974146615461553366276375,281815159004980933183323050761953777944,309093609473038275583358820588560703632573084403644000102743489014110859936095939662778820007238287433141721092954394,2529137682954616314322723085978704635474519401797922,528804409455347000355631344335821091,985574720703768204152118810611526589094181,35977477782177074272854206970365683374856489,291119349327285688964126331932235634988,362234994718233369408034506071582578990,2463369306447898535901124151456407502280315315001648,2967429076082324603288062675563905038326067,12114131904622434874249428088745404909941162363805573257524,4333295112513194257991554461672841353532,8609122225337674333951574607970674652257196353,40323728131241499334022461970913602,34400957517845468795921689612589380,34400957528725801172453352184944976,8615833542823565050775148882,27098418445551609776146908988250451,2480459036722784841504182872933139854272769504155992,8507037007261605680949664089,20721134342616278675447857262794545194204023640496904540,64558970806875445844554490681695,123125231877737224544,8369199392813455730207988085,8451637450077722649916709246,69909260629505039908664060516744,24015403003335005581428613681813897,173086936721102476723399191274286866193139825902307137591693,2627252695973310730971179382241001377278595082950455942022145196037637414071741629650559674593601947489364728167039165160938188304706602899876,93546855044315597540702737833491699019317717768613,69907498015659915682935819311530,69235817621356081910089396623790,70580937397474190655024633321908,8533844848983805534307719605,70580937397621764607614309734843,85374812417503805733884641100555489375874628401213484415982016,29856974723800044570495403303639490,29856974723800339592255804840253892,2941500292524812669680147241414,13364714111732348604591701054101844184423554263557134719431,307072032952570814113705351774661450185,3644650234838314113696827480523,64551321932034152465048713402831,37971137020589300861722612231444949,29856974723795912049418941108754903,38803245693227777485462886108519048249317848,93308788482253876309014989605873498153128709248151131937821566257175012,40891873363220765287727499201747429,8507037007568299095548762598,1312285672546467313435931046814065299560935,2463369306447898535901124151456407556323510843447784,787002820264155174664452180084551628379823719857557655116341664065192565238,93319398700461106831778324167223781080835350296722620912556524672489983]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4519356372990259516172362372581156993249803123287912234732448334893537044127471301045095894369503782052473862367135882207473247046729574414429391256868451666267511263135187968204576157203426122867692751659279664275618157328811965972358017617648746035449654576684624402287700413287210250247276352201839842712568824813309963529636537703279961122653597314128103190771525865687138490501237018266318366814165606195034010760413090096700512337601202003976145382925908221952817792401880435401599662447797377282867258541031440333362402281913531735809789275331185779538180958262829330514572833464029524039485782228104952522576203798794623222482202673699845406101294545376394359477651160253814700902931402566371181498723365257330124671348270074614998770810181053419039130240045594145916014410724386959613762065453320169955972708656837461192004709179425622180087889042672337575696843794755328490506501404037752113291324020219387874825415854748584622204120819004638385426039452928355676474338257469519174068455098636661691044586400963747546057732700338288405498886280371817592791896415893221034145823661856313133573970030553910842291226158142366510696955466639165806579291027784281243758068161149203287552110084666783089932224422176484395228961216519471746068380945150885958628646940359629335581290951280003425877287931007726263487497500079909016522691945874228186102860156851226165102803407298946130774133073161757834122533206229743243123697496845440757849710485536534920403382303985721716871811320373554852910431783878452384680606119557669435584039073026612247147876072356477900185583219071271263398534007360229620897733746453257805907647713746372615714593394440263668555856979995303925045847056333037621816894316508449820456460417072260491033116555974011013207445139279337068557061697369530122475309838705626758039625556425086866623963454375298750026795637830464210489313058571082040053834871605925956060220355909677328396885888184034734166775907342939151648846611833701099147216973489120605590899889008025301186079705095513717562433686363777840013580385858672408277948690621327284496903295930531648527059749278507084679273491533036739708631465260361363801071880245441163955322190878111042612077703517213271171495818540407110908878958773193781892235051128716138556949785941149726268243764938367479293492720470828988508037472586561946090292815678987955691231319103914380517869981332181274386337732274172464417068674215491464815693871781986508226336455773612873667377810137337476886560437388132537923046456614778810066302462613887805394596176233512757642106032323550941882836097111364287916597854331106982473096842779858514496174457513939410147882841635912221749514671354529681610694968241178699087513830732886218517090734270665634758171349500111335656574753934465576429484084185393600068804703934444996950281246340672240532151683446067295704964554051524350226124055677526695899452837768862698639632734360448823262861402070014335065290124901552322577564305827859042470329492696221214212261384444385852274996996087519073705093391014349865123559869788004443728094261608706645001977128293235819744124139158165036407333973942213)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [578199712603116866558250497722915332,1053690072166243157338056527348143108073114794373552650,20317609429012217452704237283177396969877865654449707545,35977482434556397136042060945560648078694946,37484250253795317373508998929095203,4736724327786591513478630894235364530810,40242836255903469238386615511423756,271180037251692689122488069898568997645,362234426592839871549865009257445628686,69821924937818774823529090603380472608389250831437385755776207503966719418149692109141515967816073125716406259368853609231,8615837084598515163938790160,11246723358898604008595464610698087481891696034590938700886434749206,302790404286425550692374381758838725090102844186,70507835061685609888538121980298395049262920112027737188199753909868669388202020125123140671258163858657459069669221702428,70971833086654351275741919956517686245431539121676738288161513012997067007783171277283155070675688625243597920883074767647,7879798269517727965168900903,559878120757253355600389289494289196,4453598765664889211439053914544022592312,8113157069529850858218066997039737943038962105813672706769012596404991848125427275751707916490435252214834905265314622,8029427806362512589891974036826932763703167659863933632599622472920969689360995703202452600698804806478120820785912639,8634002338938440380305380558363511338024859909295137829910954099842364982792406028521340248547195230841747519012182860,560908521613374739321916929177559668153703863468886089274620226587869283160903592400363650879860828735359625250676852379458386,570896480361783624690214555511233365,4331966614783264034478430706935990950751,297767842768886324823196555219233151840,29856974733472189069246165207653217,71879655309419555348142517423929808099827594191215511611578294344791391851604979876495063938689760816177039747333094480758,546263251111705454308454411314901759949882797942583856778864019568613903849656337973387751304091564789327159751886213136620408,334986226591504511008185324701949402081,12163225639456806666106807687321028589210034975736367389667,1341088528850454624852004050854095286496013145727278053,1392033865685068596482654197307294450051176725958050120228129229474508639813034490365115135969719885712852036889082673792476067765234,249909548939921379580945111863378222067,11403546978447088606605459283387907845272441946402792833305168131846558426938416797869477726016723902145434346929881383243778171089296383]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 38417117823428545336411002847768523107789031838718211279891653589598923401444850911309265947428635799966707289059705676031596290874204472418092273596745498135122157228656046972849583572089185707161385081072304513618828755626593607612192847408651281729241340662786529636585716569342017056692444943713174889700697300210293041524685966712728893109744371382136029619521865748074743284789943084241384118683538991740407186570530883750373146878871022154187891891649349523061847480348970367682543963169141888987661612352127872721027723759741936268210309297907420724220861293697837250128283054778201074177189536955882631594833864353751686345186712487409156682531728180857689551152872785244087725897829105642306197615870253928298717008613428726685146787052737852681412729812410646163880099138970950083655282115426107611430540519941168344423824215004621868992183896346477078316664867966608779252304633002726237016299955122779278069725445137955395940379502385788503649565736093521038791248235871182197178443773349282721622510917870065384816543725170746821736612414036960376008858173342235217666025389758727897457843714495819309400481236848737390757366976528210249780242838998540696926905347705744555162639856090883323427813107665243520745751574644880177539767200536763331448152140631016662507980307215329082005780427762822938078045683938413173515586080518748808711769784898256928679354767306794162089278604510162478399699360555869221515493387918804645907636696775346661190011851864309011978625608320855034562487417566547108049352974174277910584965591699621962853456376742560429105143615154278040829832535569266659688928694049970509910030636889887271276331905778796384879581178619911471069485534661616064227951797140695467190563120836598508780227166813518224338460072149382055276042003250676715641676636005965273894663092668149353205632186227654630231780742377563904432839636397979319383898770293446030198651565996071318838410169231252192248943882785382897775580905939199438379878792440075367735922971784754668151523020916984276147307946210548156172682051046452746301751723296039060882493139951970439999510383070085906287551354058696660164136420517672385070125862630247935669787247131631011074210529473981800025646176530031380632231063792116465784069350020058791953303950106943201699911030259756826717209613500844245966209507428534580506117751300631365916234834803187712900626568731009484037209346564742485833543055882055420875271604162310674521723149667114732177401797806747158326396892038233387512599171796675675533748806328226242383404454656667952108818729175487407567123820252786113864305909833903445190642507792021987051683841215766757030315616264956624382212495807831403691388186745119914416200145719683756043449645909704242439804594667354074006637488740848514312320308741555384553406948733768526438813925130129582402478013677350809496475288005518000850162149651106797335695521120194854371178853611089340363191589731195725882395265232329248566)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [29856974740725743986936139547646978,3367343201196612512266693286988,34401264523347696187571032771796045,1631358829650352800327723979126577397204865651989126310,2521466896135075062695689343867439253848588708322634,4736722380526687740442578940262826286541,249909548939921379580945111863378222542,4534716612285116239404680327108501566255398177152009792694425499099054043287500742121326535690354751987074458055298918996538138105,567164734880621997902429308996132347,362233209648263652449639572422368468476,4474470615513448143090360036300548144208736662750625710530593374315063476868798507863594558018833975186098736131404443419681070591]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13023024573106859046339175667335033852221343623558777362184753749582034119259673563739556632744234992654573058499382612840627457382065710115618843684888998730780575262872351274651802928107409013863117313145068011887652154054670523220622635864988590515857075224555146046393982026981179847121857308837579440079069666636749941669249540824878001369515975312850493748645880882454275365104283900920862829756429423999397924490428884670150283245178840733463907614517779973426298451418681842764253045057182850622830023413395706866361497475787081655188995404845081867118710213994180227951584204353135980458105405152818119293626349122033863180608902579044248044495454330644956656190497284908354036648921654540593671311031291587869065980816481062468397415034008887657983386322845049359809243252743453125413476365156211735948258479924986299269047081484206290885977213532098607157660529151525225238676299091015504423637737586109057292043525047191247814736534241552113852850137327548230523597488247454813202320178925036269049765984123371000009821318345906342186885489331619775424528346237889691578828336918728298078630628387761074978955544487148294852490866496622026238768291097340551535502041911538905865592991987463742822779424929655914989698579036032471799991409364769365746235423540804554144961472226422958109017271260552382758825252505333549841987927142146886264820862635530279133250846003408101071682307770802154010472606474969060257855174174561599231460873105607001923675450828923508381403310135898211353166939611311052034260422260844835802268821672927899885630383069943845561296373993759793061012687908661057100007770006992295523035153033724198884777798301509610984786170189853807399351616639003023815799583046454675144548573053725329745686669817499415882592762458627083072060462966172008649488183328526656555693695298847949788893871761651702292097391933251734599844059731485149187306325801688622937997053947121588890633878307693961198135256064982600246251315734371362865803701642805906255485253467917874551617233989620266558761464457191089745761587588312540355403421267918668776455645856314471543240321174560659095206889822662488416146619879011313835275122872423594394517833866608736463394298217585974191466073280748379544625590563519322859396405532024204598685796178053460098846408384165366215329491291186361968257388327895020881665869654933110495931285097209256731195391332796445826091343377324970990647194501756971289166937618689801576099463648394611331690049647315075689695315973827770020161502631261664856583188061399452973119844284407908827778211943960945674829082368465742188311474791240942427013352038003698149719221830018323954592163987662952416640879681517416137574715115174942823335881017837922364994280580333614245845385650456655838525100018295002616225881932049851951752561214174772624056518084)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2931567749430542671314674818655,2439314162932590058354257566241443509444192,4736722380437556057614031569266182364910,572760915008339202055508137424527093,11676239053018351363564412300298852928701664912406222593098365095825939372815044716159440739667593821327629497234476823847257196822896381,575849358916059036645192398852874203894491693368394778219899214801287977852160590399280750530218660916057751771729142810255106,3022379892600531615642642723446415913099108553951575495136927730479727747033507261676375693258576917196984520903113075263535575047939,3072287947094706283115054178760991419760964421308340193489996362930790930574008522891095232568451429602737562700418339556457109888772,24759352733128636790013121725438616597882532299855477013771397551230644267392175945890842816047834212579590150603036361139765169407237893,24895634993934063081991119939417617448073840054984349150074176963577014133913438056514503638056664881122233123404211269502302907212603142,25077344675007964804628450891389618581662250395156178665144549513372173955941787537346051400735105772512423753805777813985686557619756807,25213626935813391096606449105368619431853558150285050801447328925718543822463049647969712222743936441055066726606952722348224295425122056,294861819739838462502290503202071885714492858121,3061197268318223023676740522024419084947218673006836927189314444608332445342786020398935334944034871290347997856572725269141213257482,3111105322812397691149151977338994591609074540363601625542383077059395628883287281613654874253909383696101039653877989562062748098315,71879655309419280076792829040396476106387099487815032698187938980618241900601778125854875444075722349664183961389247864588,581401256661882968144862092904065353210466998179960967833188731904666347277009242842210736789208291449357079487473390027120397,4671454717327538345688273652747531893766625804108053053696702268815659187125144309738104061227099074206697853732671315330151325454,8029427806362512589891974036826932763703167659863933632599622472920969689360995703202452600698804806478120820785913615,86955782183631735634058186407539383534244167757272288996081061980528803524113067692067834061483262370524676679840205485720431928887355609056602027564816,4763388597459166841285968058451451595124133663462329528971216405713360232580577915473791577511637425948532574890191243758176149265,172346271447818438852161905808849584856896089279347467124865149256823962357146958312200291923799196865320010430458277748971839359432951557662722596630,570911811031785120832593610996784921,28558900489821458225935693331734298,34401264547526950503678560564977435,8523184196511080907520845758081857424198073142596953761157349524642923890310070123676737624705331405601978877789445916,8577361955031123316437729438219554893180057784093843750325778428073761757745878788267432240805798164608087991276117789,160191122137019935722159551613045088030,29856974738309073029397391865192223,165362955629878604002875106098059904822047648428192006512418,4671454800191533456953719215338844385972651380742947929056465926923589982189027544958010075606975584509818002162150395078726754096,1038482426398829167845169,8136552010708960080250357677099198213735728201005511565728106895613762745427253744552235137079273170876563840634560308,362235157135993127840170233060392804149,36347989610424589054654002088648502,4199335635830786269336103493431,36348613544293647046421249882332984,69691383182590831029883487756089,34401264583795167904051596503588666,291119349317379750798204060474693230395,249909548939921379581107241449963560764,29856974733472189069246165207654205,3307912407904249240252308234046,29856974740725743986883362721013567,120309170719876251868207006776549580608,1050918240397635589228058185174552110178113,40891873363220322565869724802785090,362233209648263652449639572424784387907,68258453331945841872707645096962144538701590813206206885140500741043702433956759085334054784561113055423056807812229340998,126764632968600559431,69017936546041208619382311558984,4536115777825319220749055139658,362234994638950804198923845641690586956,26773998929514030035090420015406926,35498359543234642780841509158991834717986639,4199373110760162767775937896273,29856964820279730287415812662140755,2509733186145998845153674625098398145722169677139803707612463328377671403326456325307998672512685272832204914992273454932199092327571207069531,290713358405360494887909672102728216237387652958,1661662093611707943582418093166228608241628521485939352101653759423969992491463247429290386393622341813907482384327297619554915285162292508991333,570245937177465708794812574802558861885197277772260045587941861798906674372500878885126199577795352812798978435686939282743149,2627259828078297620558809510227600026479263495608506461923036962313028188016692629098730100548411513863600412189433416582631075557491496558447,4912451969686253803995791794034,8533844848983805534306934644,38268557044842986104471024212521717754760776867124474128108407360837616718344108996711127550671778732469411456389086141639140961263479,4823762178032802832933315371299008337645495798248503692515022275837111137480411701116668413936295225620906145864018189987172425594,583287600298283480776603022431868739055854349607532129222688376142498742351918870007064140504206257376347831819783252658462592,71879655310622155934434143401185965257921034082796072056778660888585444034715191660417813124770891184537440371329384685445,40891873363220322565889516012085126,71879655309419280076792829040396476106387099487815032698194521802365606670505363739168677008424988865789760356248023310219,40242836246231619959664582663249804,4823762012748654050936061688621854058356246088943822117540398372327703672469831437416098802833804996896151966090255300013638918035,169927083291389162438092192814874833417772823684292979262493106003309107473926364332372579149079227949148729010323173676096266135,69691375926674459633988532281243,4717485366667383899165817259616591017999598460601426842597242767277551894313085181094158287615402411737540722000480204703653797790,4823762260674915400262791221853615003022691979732294100847143095251714312680097014582796556151076353183670354790242489715367452576,588838146411231290790068420692089213079726052209218545163571813132258181585887783579817245468583732778487177535119650753453986,4762839094513625028295218681354958669361432517862319992451507205237064486756368611461970270493015580692642254112289417180297142179,68470278517257658579512748258635694420221967662700891118729993005026211687167024497484413853786846338440540049622108839847,20188221592933079174660605677157984482941742296179253160,313496019316770187182769683356824076426680328054564233719529227886637991731631956979862997329638585022794780665981776435006761448887132075,528966856911151888086497790519254963,546200026307791707756688318130814200194591624059248225323095934077863935839463208231208643085802668282564907105961587490529206,1655301149071541764606493035640075980241341581257777081,581550966646875081539933227021731549114855856070568420469805990455135618140345798094168008239840375216954770479731300953595835,71193745187807467917389467157217152536163828969840115343093944299081200865363397861345658160477591724338654970232430501820,2447291985610431456698450501250005874702956225470398,69691375927707477293315879182275,20743082436344684942875495531297289961880203637573932814161196454456043689474494637934805508607475483686550416776330116964295,71887843542439751766905850364565604483777183332145914587496463440912779803619812966215356698083812230415048650613321736136,2651904930412670514137088291321650238099648903480355820660167625589779134131411772517920575534997779625557956243904330326241952731767920238538,4823762508560804469892802495747335654842256234171829078495535418431387390837636340881919173503836424528600980608581441233927380943,46359081906264985874171355844735462786737166791461269065863292503146242703315455251450301331587572578583187206155872447340499,71887704404105370748901132004205250851640934144316615756387917248501696060914807366690385141456099668056692052208230965205,319628721052336953207674882147826152795039594523104296207670408798718385411724947627055292065550548716271017812258756634836953946187210710,20742921001394936689467552703625215444704904801008958997717352562171528790048255323444922086498532963023934630267146517716953,362234426345247027546482342635132526555,11419370053895838861995490939502920824040464353,4823762012748644199532250182955787281029548850724962051817079593099594971225075643749045268105782349902540189322097791269288910821,4823762508560814320394351594367138724602281270075280348430353034793054377910987402312362047806489278095164701837491642890924957674,93546855033423901963948141558262691513805565304813,11010178381725551038460144660317675635588444486701069475822,8244907527749044898084125037374593151699697483999291544064964702475438480298871073733624369280206688888782067607904239,71879655309419280076792829040396476106387099487815032698187938980618197003271479320517228226877661305449820131141527642099,4823762508560814322499067776915027633905238591975126995208958225911016415372632713051548638720089307625094286993669089921543020534,24309140885626566414948165253199162035877814263,30506011840789780536677429768101880,4823762012667948890842034334325575155270017360083399697364966020086340294722269083682846878854390189004355802692817199327082553340,1631361387635002802742304345586505555779840617553240061,8244907527749044898084125037374593151699697483999291544064964702475438480298871073733624369280206688888782067607904254,196734181878692968323995854476166864895]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 238451061318196736276943463218346552899481750853291780297865290953590469933954475268332123562589122930336005851653373550482603981893160996413329808667928497417611228649026627971069135643193486508439443582898351515066482847891564428467307554541237699409955407085677468701980890457326497941127345404709560357372560543578631431299349039819115116307028883095477918491070649492801377949895609959041185595052404975089433892403240900823121780104434022503675553849273525172795150352543391393884809898231418648677228993430228909447024822914087167056230824153835681485627893601667106120764473183712327019419714162437022407635933865945813298324359863999242751228668191574598947760571677872660449516018435312031626044069809825886266076810565013741277893267613863553128730237319329320447469061139829616907822118464461977875581312935358346326472387392319069331941283058114673694364420684311732336417404540249034516664849120352380424150808807814946854031595789879551005770820513738191611683637437146833671136557365291014713412243125087336967677795440757693659078675449928698349950793434207188719776945551643242556733572982047215368716848889957204532960800219557856883971866532439088219612520382357904017755575534961887353855702248251962639776612255625305752222681116741576485220200701696765213037807991739951921502957852154260157859678231024083861088137920482086167524116242860581344134209655739793382532302170509543815606141413353698479829792650424929440412064959555745131571836903812877636777131011814398711598948965644415898086771372510647261197452458677258259154913687449465614475806919483184584934087611054020390517199303734747554206039055951733084167997458677411707287885139656236078967381569995999354169760471926567540378524714214617019316630176904845890020308567036432732695347431018882806933061192114727231233757647257645739608967273894255599919584091112830811723960408596166122091727229516366144341560014032260759098164889106273258651357940230768644506352273874081715429141190651081356404444597653886928287586084647109161311825769833779742526573401753256391946082689566915724985866047224173731261726605589540040084200813281338699141153442513591353394600549655879350050276045573875838473249428089268827726548801612196589220418588719316570510433023902628936938378820608568133574897727343541950768094333588476017330876053950088195570919114539343850981524684626924264495642035942022831450882229120372522808230391948455287230974925115196763368933022485911290397556094179056421451632146328684073801506550665020385507572409694258202350514853536028015767248882069600018064925772169287983297642435770943789038216519898123469149862063837533502281614488987509719368610938806139455208249727469089548487981156797022363055394922448995567498469134839182514520083325346366958773222393130991221339261300211973012007101847709740205379353407937884360611185240229098474538195911062696597019901628462269530137071291075879431606191142459939682319562396527256610625036003910487813580643609931507285609143037070605590582881904398702608509079741563858317940011033797427461636344779571169267375983353942160218449822710553316776591384007618933014618436365130353728676747730773753346026912693983773185089999076901153040092445623658739389950472534461788461426730676538220)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [560908521613374739285209750957502772505025830046649962635555784724956570496461144467328108646221214198118207106839122662236177,560974005885931811404879126159522884889461400136404438999607791735042232546553643120950642575536072524248367172548768965959698,20743052159593403728032548463844954116391342562832408065026736187576801072663172090099834279901233603576195695700384560554003,368942857983463331235983566673263890303934912213232853993003688924345715673830524493661172134728411502162361903952613105146634260,4580747261503900359555030095440128616600115650995833148587325365814323177321522594146525352004759539816567886852921792860161941525,374358228479793047758597656876668350662209203376076245741383531855233647915638387038661122146650559115633829112861604456375099414,575782280912390102730122883081182159334371703197859675242844659834209670367456949990334295720407880862002093995070888534450199,375035149791834262323924418152093908206993489771431669709931012221594639445864369856786115898140827567317762513975228375278657560,25122755452487657525002450315871453126934258040596250200424193100000902670481492892311629270512385470481212824942938682366999709331071001,24759336090339854079727788411927450859757437360252591170283448000410583026424793930648533745155503687700831564139805593400232408516763674,564775319792401811496532919423133693650837945473367133750198850182184741531876997438307477064816305425043713757615025721286683,559173249695300336511119656050957331851223458856158628148156981441285309975058990131775262946252509109276127555959097361801244,45036969968684488676267525228669920707080357425532706627293994912597431120842832559799922910708142008888004782105825730732061,588838136294762742499188228082284488473343092089807366518469614859922618914732827754705258858806340240869069308328980504485918,560971746417288485359863177230247406699000522451690194121623891192061350098313271573258985039920829644688895435652017141424159,4626633635499628725104558699172953106809203108484842735052833336017731047983672368195618709042088292118441961188869991987610230816,560908521613374739175121817389979368466707540548976442706801868347591489278422560696981955270323719360562950762605226403930145,68470278517257658590713112474362712395960257210955784848305745269150277899300338988617226008767213416527155746616511668258,23238612482852622938003934053403255117115990184,2967432401262328458466435182585465026748586,71879655309419280101431661709214764274630850573961284686319848184240748922144384234184430866350861069380136612991422537904,29856974740725743986936139279147198,4823762012526696385651399520247217621102781390882248690118959087557000292773370433311075087917580944754469334907560980000484204736,40242836246231324685605836648915138,297767842768954025997260547760104415427,34401432944856372511155326750597316,40242836246231619887554211526123718,40891863462119040783928672781082824,297767842154857184562405401256725061833,196734181878692968323995854476166865103,11010205320123730321662732990636512262117062784849701609890,71879655309419280076792829040396476106387099487815032698204394829709533906758293554264021111454885280983561835428114964903,39516440500600541918125943682793066716572901698126668402285965018584438232274798300046928241411721927045898744760279568207350125928929,421298184194587921014621391583066763500021925820680223272388239846,323717199973947318350167198733740340121736939899958200892073936236900226224177852001186294823382787378711413771460874784574427800056996346,11944412233057211075544393610842560281778461320284331526537606140743068771835399729080018758968458882201654004057837526740647445721217721075510307982988648959]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1247089879148238575222290645768830481000045669889280047115655465835563505909118885342532624275903181337321559539011782049095051688268717862975735166140220987333097440767314744516050333815757152136296820113620120159325292314218837226402694876855064196836742306245209448438150738266477784277812027874036500669928867757004693669070893516966364448797703254970248979032198351900818880088855470491228800573532351125156276297177221981421556445368143102225589517753280119734368191056919797842730069726373103187651463042882819907162443375272276628468718035713198767332411739058861690959669465215202054356566539084342071986586061835281176571819888546348363171877396904782326576150519114101469578434113666967829592116015706820007580063629479208466258667348524096630300126113555893910250579574463986523451565276201529858138277690241567242478160233703295806857777878523332537126678520617169132152346929842793130199507680276985890316504990394924834301780715743356483578284134309728951985787045865894429891582666863052740000520722196371429094527377102611512582346860276176136426226839476319092177340525287767488331298127380682773512962164188683750384415400938843772612795557411116034299225140885968145227645304841462742016567713032673337189125368264777114761766499714544940785893271378189046600984130396891507920621954715723785777513627046554814236952249267527597055391987090699181226737429023475615028935527233890421915199062708413268698373903735316016473663029538609177930283415832419508116764688425536612013660206461913716475255074015784712062179427759838786425931167762990573619447362559288918513300085481830936640252974493942439497109155319784963999607709360991085655567409603857674204577652194910891046803875794552806737740918072543677057743508261900601109060473915585810391712026258719091264461241072780948034079520357676883306799313006353728436452161760235767432467120456533488688950928051097673897875275221150780764588308667993394461019464913181464605990881018198677024989140377043388618720567657264010628663842214523478339906584657485261294147997963321620043407212040263599750975816900956908736790580681282070012132778122055568776676912076361098794412381759797965404771895805409361488365950295616658545544165725317889266431939082688429262225156082259518843052578454617396699179897983591190137222609689385307358574733872462699265369220432008954184998210978903648441234927135236247880448277792533788161611401673554821247711917079767778428135741609016231870787087958947224136908111101197930874533530263957350965014112255945318036115538951974041986348190246267853024379279397340471638233258743354498396409498392340386592105192272061891808910811924189108729077285353495502267023959066722103255514069822835337824290625581550274061647842138524931466723365433588608859765594721913808983452640753300918108306023880208028674252147904289806256540850524236282366055599862091280933787866955617600197821830281871818561391236728339617244800792)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [61953526470346557624762171866404014497086902392284214063353428917496488520,11419370053895514313731271127097062511234523838,1393966070301990581850524387554148812333761,36429624334420296099530252088910597,8774371986013095712499124638720272962205456480446170983665519895094990366603364841324503572080222742812121131227653039,306399171608541202140772594825159462679812039730813620152853411694375795842270925337156688026419925828761839151606514669151764598858294197,4671454717539370922333728940781572181818647042201232610467696172431075305313318187792749572101256204665475094674623791697930331071,570245937173771770713900592376407701875808813978033820031335726173786521865852842469048336082975265351403517594361317908653001,4671454965465642123064269934882864555446227540777323707923960012802390065646951016919614972821850468063999299191585060917918933970,244591987919657472651088220817162937299,69610099752657686854724193405323205795386818112552956546793911886424024105430522685949006805817782892350602220129405215702,69610099754912287734187073304097107168304581658833611793745898962303023438101443350059030911542933930799980175040062792663,163707095806919658788790017937275737327956582179803,329669314529127011824483075406943396828,570245937198398024586647141884082101938398572606208657075376658315434281470606256564038431974695702443162131763391684642186210,313497427839067836123662567569646448677547132959785078786235133031758514156021869730110420472958174515837987772414346004551211318715196403,362233777308130038105880238570134938613,38803199170247925010986973952662101699306492,184169367571315322725134444112179844047429137703935]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 559875668789608004957466915438860461459934773257240428932027047210207626728236732462312890736076288997885515135298859516422370567734967748956482665560492968221317975707772066080476477365718811366376749292341238268541764471826973839132595658299429690958291300370164619965690386250024524852586760456791488349679844896752170476658676299570359763884312685821086248911705989230388802334869327562475821105298568123315414896664331123191721938160552610769782222541032865700261576822163888967978968380718503911378548478498118172463283296769648669776620313834349410219048203051681612333748040559843080872762196612779673875631351443182778773875473850085286635896023477604319839358320833550045378139005997684784737177360942125296888249339199557513007492428697084574596652768046645261322017469302541972076210500541881610680762785206682072344764620264721514768649950641917254629214750188975217525550202100318106559602892522361543564604656995578627422834901407041311543331356205846998236737128336061583926092914246989435218930026579693434099332873816463624823366695169900734161204976064679206441213011061697089085554985593580874812517613030185469838059527951900147983183538491630737024103544424156656020457804233556529590648989737165930996929366689625270410682433605909878755440414502375557500625828466226167201862213624595154100189231296087127431673978798368895960325028995446866040973203070740071262714371315655241404145359493116519821929714406492489520387106078988628000977048866557546381080069609235253275455117010205740300448474112155411689920362388597600018875905482626475743121888781460881197316433903145079282524692377254805777171917091493280178569083836342167368061205484662038955455877963299852800439956570762798806176067107306459370324338604461449054503850282504154813477061212820166712980121434258840393286745178542873576757396948527137411671300602640715333865439253310574513266090237452232044580423402372682319984869117765678161910031431333720077375704910790287602791984603933124131190694210944382584321281377685646106128265662806919359591212676464252800627369181302963205481067140120474677370637584239761007835351450191498457255174617839475803321717875555175468104675958776938722564697531923477415433389432485181988706941534069607794371930702008220746988553310878754877442915795046982121397478396121837337039745736577904554138864326224183555645441272551404775163901113002361087453846407393878966961661250667631804581832349221097689948855834008530719549460331255551614422898279545461965954391565537592579049568382294050943644664853246514384105081761992939467236471024430674762141038529012590549699123036773698764182296500511897714213193278883744929159150092144486539296298517565084264719367773483742760031858145395725194837234349004948310097224222816365495227884229581013637472891440414521826397921368876944026363912123351133)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4762839094584244505213400324050641162700918039192405563900851104072903188994296888985741505499154406083780209323138871403049231361,11010178380629424810461967471664912011051232221959120069634,290713358404030455565921243830177527823188730884,297767842154857184562405385863562273797,11419244798079120831318392230103680640201270278,297767842154857184857697454617018770439,2439314162932590055935668003170852045595657,40891873363220765341764092290704395,588838166586293383821141506573927612673668454557164807232317272367384394413013059692030372660501849817503301642815354179789836,30506011840789780194377462024152194,36348613544293942338454814940210318,2532120709826915751199292313012225422096440972223519437666420181405911471526960255817536336503324158327276041218373559473,2439312173633945272344174482106995913532595,5568285393234369653363092178128901115924459587674061502247468998115976456387865394554168857127197613406112893260829664608,20742921001393132898671566608434737096702506520639043752063913829752080402056208231004890286588107762900512323955096926922095,2532094848803092857601019617145822512137190700696828385004950681918343717358769976591273180449419302846333539945329829270,69691372300930018442830211556759,587020232406450582785051992825413667074044341436427293014724621495522328423227656964352608189603477796169758768526652359157144,169927744347357952686691144728268988421672487161952793845059094844822214984751600713384380391453342266292962007934263963703944601,8589247504806682855256204698,587020242497058107142950653594999092720197939331066771810498589025252839700295926856167445693864060028522490843329181102744987,170604913767240972556177666009868463808640864071847351889399097395247980073826609992452002426186789875762082323061153296648611228,69691377136633296910143003403677,69691375925493147428529279968670,38313243082525698025324901408893797280097695,173989520256838650279092754944743091661872079485981705751164870370601277133146204805247105642311996788274246501561469248037037472,38313243082525767351176026633343068502336929,171958839053606102250780100489586961646669760150755208439757435984034842445628962793013490927976174064043291768529569547475330466,173989520256838653435735814070982076238355753809637254194872313794455611110093729910801871922394410552553779584551364101067089315,4565710882679937472811141152750316336658410181631340604440496030014761635379270014830039812454781531047947617563939468930441127332,1425322150026654219185108923376324820398152455127712718884077770486561572028568485286624581454919659492975755782741489531595159348645,128624276387480854167243186121730459578322200700326,38313243082525767351178093281168873294505383,20991069220407744290373171091938889867126429542900977798004545187314641130240425420685439720348599815271269546989706396411304,1392033864445235566230875944192388024698363358552678780247307022990416254428755807168434960053902324038565732611015501161820892276141,2532094848802872668294868970756193493249817690507695770499158632079535423910450249695757975824848627003880709266295858673,2491878256734535066626023322125304337871468903067444490730051231765681803325684459626338695615635955584879121105246988830995925746830628988408,310452382163519707994269555383348327669264442481600925784016435384488312497263614061077225320361358147030404425135213210478143009982621183]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 798583950580064074027036435546537326564658042899834706075878620899126678351265110655572053681844677200692637740538548274565549850729815784466569996439624490412241386571603467811004187304272630590758396750332896497089184290997032615522634879697270329619155990238368782914686107030764959925829387089238224819110362953363745645376809194063189581185513201938551131367603210043880245134061000098155804020774659479788344030568490005074345017756861297587966021487815555009272087259401909037496491884433446656966847065329105420499876850878718478089634860056497054581879599832572899638118045373401379770066274008138460064870400030100465118281355908758871147118150380645903282595010167275348310393894910652384581780739896908042358357836791250527217926751736834787714143102948253692656715675553796716648091777941690551574434601825249331648914569758808393828999848189660594853162261110179095718146956526873789327562998900458247318397326722621660368605698113110383245000694710266448890613059403280298823427931527345167951666082797620550223668463045033038269995935719835338676641021513898232923618897956351748837706931245101797849333419863125228750359033126429406121723436525392064657945376131356532466255685547911223172527991511341573669503400797331900872641060460624914308733786727815781611480104271839382342055124992336703894433268958307112852636964675928017908363018740273290298320666282634858712584329149353009721964234231561294960564606366946725322546414709716463630050869491188065103150813762534368444722031240113572429597826597685926919126516714965725018852582517292093702576325753649264746469760668771621680909037670269315475262019146300961184163679982270022263616845379003861622147497562721186662767530021338822957540632032659670261069235452352405538025211073350807394550213463690678772410367784532950038143197648038931140224186229999079026578194220932298878068605681012307558942562447663759240117183349535899049407670386750220426047155286655533379107846542383827016189291894752265724872865344957122996357496819922744720444818760104946356064012875450709033767545276808312296525808960417841688919989718798872834200043743322506156043619005982664494737675480601014426283605234097622476171307564371415103238751744411377224437023249336062702603914235422050178020366953579807800842398164773162127874449816656719769324779535034221124036055469196078338797952778007542596326303656839150118254454328548961610307998353899000248033952514781409126549146086176551433415220429059862828347490051115984938829416521005957731709928514070958978842181244745009001708055811888817722623366231499131665982995042819922518297713402761355965068806365642500557666672084356036172653789075284129263351459112945580466819134436880219499973245946443987610019164832594033271951102434949590431015096948287298383601262972240530358439361719707588342916158646998358247464881172936746019629067953393747415919767355134782213749396432590582516343564954140302)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309093609473006917516463497406761901031471886048302706359760575205021414051568633996064116900414372446678694592882219,570911791224741243513593725497484845,20743001725025472232997784163317069722745698975139523545907929353339296030605416976176007818285775783737226775648698223404592,374358393985911812076268811382700678578372307106713595631053196521863780406392595255952332445285930300667940971970589036797601332,32453598578868994207128212440458806,1686018005579074404149935169036528389103494099539644349870841708225672691607664876776576876594613984910942479245496685903563100559312909416638012,35487470508304498970449370584720874760415002,36348613544293647046386061483714494,309096014802666939033436937790977877629798230207645135038729931893596155267240140348946752968404475105996196584466367,5476889756373298713031999694784,5729405029846300501872826538206384201671951910143198759735859948988358,271180036964455537027206124799605352393,336186096516490523694491457273892168261348567305555170682718185741992513476165331323817114432525027610626705678510026,365737601163786383103700737348999878615158371758404255683679405795176804804788239282377814123688714341231676671240139,405139607360180862315979777449143492420238111028869702351627699199422526576285449893792080378573629982038304661546956,410064858134730172217514657461661444145873078437677883185121235874953241797722601220218863660434244437139133160335309,434691112007476721725189057524251202774047915481718787352588919252606817904908357852352780069737316712643275654277071,454392115105673961331328577574323009676587785116951510686563065954729678790656963158059913197179774533046589649430480,464242616654772581134398337599358913127857719934567872353550139305791109233531265810913479760901003443248246647007185,5497676998130430760054797096170191874328819551552188538139084661372180933219314112733846237260263105445753932755843000276,66674807898900354964207725917257172412647825932447659652662322932540258384516743196440092595244778525987756815625817794521,70294111195807987871727587750594995592589318038134128200671290869297848849406293791404872456606227162575702161661391644634,557335938588942118065638843400282892997920034984934902309287898570316242312725692485711577194657375945105230385211383073581019,4717485366667392521812149419936359221774724697105697518529374159053969900549089723614377375464633650602141152777439725629709854686,20742921001393132898671564694556969956537579497486630006686140854626380481414896499190238749161084964714853569815587787483104,4676909069105394925903251599885962684385,69610099753709833931806870691417693102748441100817262328704839188500890460676952329200351388489520043626978599087712085990,20629851660078368043141657540293355764314375025644968497674353738207621332038097179335102655678230299627192414763457746123536592585501763667339255,20742921001393132898671564694556969956537579497486630890311879426242629265985642756999039316491310666206158203511215866619898,39021725421034854783195300432414517213249667217270165075947611483127193071529365520617857877728638462966325863386474335793896197564414,319665974649794699803818921011826246292540749230845569212057393123369362530397198117397523022613178386483494921786351997705706474766968831]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 54991251839417112861492872539045756978540364026506280066663006600262152678010151670206996535070302912119529664587074190755860349652388518757472470320525317729022836975420502014179382381662697790205422347720319427623912531039442914167935842681636031772512333117735126542325643876746838592013504939251163956480895575806647992871510438536071025652810923576642707483957982435272714186763430156169522545202483888296245817779627853105728908730580269322112910981623241355320130310858062056022409174626243397109690307707603815789768054138764319122475842117289733751039897517023219376907630635433869273767933035370360228048185307903284685508247647090217684858878124204305857530202788210090886754109565453110249144706580216551038205053222400815303431921065855639243208888969923038660474578593165178265852648541755190245920897150077227592829749273787613630767738617767756650907599683552559806955754095454993291537693858361507952767061007348394945147029373307477470046211530365552964909136486617142315762263287083805526033924251445466442270771674234061314890663553886124138497244825589966025632528781032527248311956630694641061832837794742309069292874700003701869488935550536851454020945551977640123104597637798845210554377805341562252493942390946638799715737172171061271104295633021453626017244446503712173359597529462287432146462926854453104008927095516711207598810130994311999852425295745834353412718590357578404458963334813031577821259815695538709139961734931517369624288775534377247599845652256438304154326626625019698805251748048704067180195786364137081136728630279061970365059202640635697756305819397088993486287776738711958805137028372363632730125614866692545509799564167625745452102223379148791542240020438036664238135098967423062747823967284770287578080547800210634382274437880964093753789175336394390854994070567928137874297349296143591332841673256500121404764072354783686144381584667342938431143780914637414680243772672881523458851738353010386709858140450391533727947543766250631725954201033560893895137976748174509668741192234312299469821369291945164308961616587231374715057310414448188915208619414856876562642936106981126073888042508079572134475520678813934182089800551712686459873970119687293501235401316173288091071852363508075422589679877811150478203447278255073790102272693801128328447930716168739837643817175218682729540962114082994986215207748945915736897819141259300975670597357036573900399398638795731036497370830575141606049712576419702382497217955089452212538273519281363653542895104620522223570912330742028975204022435930763207943625426870522781975526951929180062559527463154094092750990042005092005097831301009810135114290357354829340406345373848508858386745557645005050037382364125285651821588787724284038076468276034366165482599766259217473635336125999028816102191992768640646330947341488188652349228463187290604305569356693156497676117226079028616007602865585586469616549615214484113391096782254754794413727124852590144)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [575864912933115137677738422002360655776940012411405047439296173075266730696114903003552540263433282364366657065604383187773446,575864912923264636128639802199290895751904108960135112621679798244243198775405135320924777151775675938758503086763819401324558,4717485366536225698895098000005405086571648426811447126152489427778224479142579001903677518793227808502431066417094142454686394385,4762839094574145275042710265070103373500145649090240248489481997403213381866020436028837551208487695999781804190067170400954066962,370973704793714567072095213003788860902424238281734867988965340460985152518613906944182971156524173296210151701582840089253357670,167102995180232298413995388809860454779069322209998592785520429948522159185544108608811822599133285577168736765140820389467107859216939985004,69610099752657686854724193405323205795386818112552956546793911886424024105430522685949006805817782892350602220129405216877,21038362841703558601648008716637856687000300458269052065952555374675072542060738152183947075021054688252440910557249759765035434350709269493557365,11403541417535369758563334682658613142039481003098264329775945245687871958997517955603695114428911103325417113195984660542410169174304887,1392033864445235566230875815754225237065366333386018594943352691124007807494814155672226061223362019905710921809440949219513222670456,1392033864445235566230875815754225237065366333386018594941542998004421991591282508633724908858321681308822031208357028020901908686970,11403541417535369758563334682658613142039481003098264026182047837034968566733911518415605649605879748681409341911171082911949709472016509,169926008843412544705917457977810697883955851243440124837862482169835309979731161233777498697944387497901562165004296539057793150,68014217537519886867616993327680448256744617259564230101027966235731356304118257879553240902216230591923983750400762292352,581483888667832250768829702120639209615481452216601437803215687835099179921623549443066648552170862285571182367817081733359745,11403541417535369758563334682658613142039481003098264026182047837034591099503779691062635301257374601634957964797990202476911924070164610,20742921001393132898671564694556969956537579497486630890244487787901057406351717318430391775382709727654855218879476229318787,71666098902067992736518946996642021261185645829466552670010917432707035942920269539196970061167883646417499149940872554628,4565710717415919414224966693295009506306225562332133008192710058444072127558744277927578103465365244240899891767246726436990593158,546263715109730422774570265424494445909085526066890105301050590972352859016507528909443546587977042923172359664269749202823303,45036969968684488676267525228469655624682445233403779114184201677098236916790493866672670825274528593746673418383105022077064,368942857983463331235983566672170264941543406251046602879444878241669130958383918275448286831523435002562673942340856516635109513,564709593433918668875967175402055782727131694273028143857422674604554395733234552546108145734799484026890729720563150000072842,2532094848802872668294868737128536371647653747251785997327840972145779598277563091650269286755475603549423305137238157451,1392033864445235566230875815754225237065366333386261502669055245559966615076999210000298440977751284929595836959219651135080803444876,45780657933573518350088429950006523044489400501738595485879431571781943431931344130726008687019208289200213531911256300169357,374358228550433464057941387984656948659911919921280828558629970884030431769951981920799745337617305996490848336830317329182206095,368942858054103747535327297781252488301637628758437436810250127953142499528144119375799795325695158383019381127921325977953740945,368943106131682346899944400621809835001865605237665989065170479672517134856226388238894436957519395081051073853103238454928582803,373681555315970848857231729549788737815355610005153956845002842237044075567808267965769393217951274242838607660898605887253489813,379773598976122764281211747078979185658091988576733386376204564103444995441999643365448186855367730229505608360158839219092039830,68034393827317828115628630963651728045988680903554412813812372508722667879022875169961948219930372599039304294346048776343,20742921001395988836544635380711044849613625679153426525726649493492380394537442229044740106023888234766954373569558622611608,68934276542226399966716546234830540687229778817869199628865468152064020809408519832892788995792504091468243075610112534681,568345401262266238697397045510530991231799744819556489018443363691722425713532396538593347224346243814515619578864950967380122,20742921001393132898671564694556969956537579497488440362602535509094889732203213034069347290372240275717245849205169478281373,20742921001393132898671564694556969956537579497486628902352802180377696421828335835376595887301067086283951751508330859833502,5497676998130430746614688138253147472175080806211239856311230631047156375824014903133425368403608794179680722252732672159,4763516511789146224080269840854264103116479780888647615229627282186926131720874931499237603923855385895294629138379114108508285088,67572543208079006789779015277787865562369974114828165780153084335635840583858481147829514593496881170852282494115003869345,4763516511789136373578720742234461033356454744985196345294809665825259144647523870068794729621202532328730907909468912451510708388,20742921001393132898671564694556969956537579497488440362602551964943981066113544495049404906775670962289831966654106217588902,173989520115593538225667115337071713959923909870400125078922628074280449364786081836750733238719706306472402526848883167141669031,169926008843412544705917457977810697883955851243440124837862482169835309979755106476603528211356236670200785745998339337841911976,169926008843412544705917457977810697883955851243410473014772892844341002808409770785285756247271985754284030968102362501750040745,169926008843412544705917457977810697883955851243410473015545915395128212907055888287387322374191396590215651443916532889877063850,169926008843412544705917457977810697883955851243410464873141618345546012088586859983330250070932113537581483734238008344750172331,4763516511789146226184986023402153012419437102788494262008232473304888169182520242238424194837455415425224214294556561139126347948,5659067615510862533468183086503335714320687418263066325863146840830946852200067477797778202983617408644424670501029390509,38268557045338848717782463719075195361111189276438763017569447888006537864753768055496791384565971669506933940282842577059210376358062,37397938760310394238538356433179890802648587970731935937594689626589054791649051586771214327519682337874811467584181128404399542085808,4565178071326952421696576713037935548465313535236232696819908033199386606292529057616169474328050164212191610590529783425138796721,169926008843412544705917457977810697883955851243440124836978991239225758013774102301874818238024766902832437287054754796443642035,169926008843412544705917457977810697883955851243440124837862360850075307801804192554171287615237096741776750186379626322308737204,169926008843412544705917457977810697883955851243410464873141591382301706541771150961060749576653397341122085032820175413889312949,37402242627995752214449178396480480426997160433724965589935815601311914427053047496545525478021866320777776026143361305654629488502966,169926008843412544705917457977810697883955851243410473015545928881683966936597188204822836652947636938324685341219963481085814967,68034172191032973396683061894051164738161027330021016445674865299572268996837910498152259014682688871388824757063603300537,281815889637195746930143955056894093498,4671454717377972913620025559356823309713283294521405240007372999292418538407323724994479972511399721104765162617451636145457834171,3022383956111945044213396665468798174572160735715055452557429364230561959377238894823033260004957372957798370120479821622994641463485,4671455213351531192694281208776585207265791795216858685572352336000164296536790206803795579418526022899715965358016059480626800835,4671454717458675613643513047354824707693552921128429304441782937655117200421422949604723284769079787375470787442251817573781973188,2967419107278430314271948121839390065535173,313497422297113219786943666170307074769908881479358441442948214747093683860798391855126935734193629933150288509608572946717507575930267847,204621648563713196595010806372658126017259879114957,4671454717539380773737540401651103610779781649988851724617215289896480578168985303337975208748494595267266950839689918260338338000,173989520337533958969308648371490565786966200558785011777078105118585001032500994541673180287441293164236471355120510289878034648,38268557723169042079364867812055813209887960111046229434829664026939805819773614514250510476068916244536726785906289116260469280188646,24264604741408547612135159996686886344465262833,95279608889946384852096154659367091316072778693354868464877818271903312739265440965247267832910307987516751589928345179576802121610493536526,6358455235426027126184770045964235078426936618403084224439866555971747044473897273863561980996945941881511603476804034078963296125496809267758857089167998105603604064566,329669314529127012266898633420898019639,202836385689746380576261333514058137634373107611203600494704773876324053015837688861299001221425447436025872338716440175874840998532415072569,95279608934313838572497646939313709298144480738710298322630463108645798865947012697507884249979592388841232857750791473725654134800267716924,1397595453581369205380478159212453641451813908510363486396211079204029540090443147508127721538032187770612597574586687493235196143937,581468334650776149736283678971152757733033133173591168583818729561120427077669236838794858818956240837262277073941841355843906,169926008843412544705917457977810697883955851243410473014883347745836318783462151724608727930756090128887294334620930564392331588,169926008843412544705917457977810697883955851243410473014883347745836318857060850898239181762180039549108056794555335617644964167,13364785950749874492047203013352335110977574361691255056713,4717485366536225698895098000005405086571648426811447123437397399757107021705521801024789486556005471910843345587049933731847579984,8244907527749044898084125037374593151699697483999291544064964702475438480298871073733624369280206688888782067607906641,10614719504465626072086981192268815421011083167926243422370380179608236305018205378874747433688945996074513717959628715641856556955301369279896725843,1686068988954568039342787067846604770368952540273712409201517083569490896582056152449431550689220581745247619035556189935366976521871093506615636,557272713785028371789132899540363115111717402498899935746113801398710232842671423273780562360667899303762059907380728742127957,1344011896296258296781063657258440197182714910965082454,13339607527187464409825809647163978699686888869453733800347,69610099752506958074165556330628203951214506505836222970114117280533634449767180228232237047156677955696485592850310998429,20742921001393132898671564694556969956537579497490249613996868574648383016871352369614797927958054759918571876933893728872862,53121169023318023610810116979354195318246393154276142374253601352896759860758579392173785434507234476053181927810680162838728880463786468949987505520901808411545295634147839]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 46267560010967069025903882538511625229823542983317787362479934587190078955558105960293633000797617482759778102130926467499745380342170987593312795331579417352192496721851882051672244343387559416520596709460867146919035071204825971202766033982080048467097043302117961853893372880884778739844071133350533241200236362459250912659118113681749529595575996940419327363946297887718734306557408636633916916212043265464738369203677236999945702944076540819090105363986198275944005056997027528342372646083948032470941872980164044205788491354622775258361127469001174306948032237511800027265970437913342118016030878223790809133178213069061823597324163211077968575758193568007011483812193683145716031229320697158239276765611654169574997624026031570059259892418843122072682857000240081461577145650528459743843592322389701906070239413571307785937592373997798353615283876141457894673094153626617465378189760808924884096133647127282398085492418275244949650749983917520324460808106110987190783515805805685712304333218795623751777428721401309795519551033844172718586988496055284804169905354202856045549788810846194930505524123110479610523338873090353363275703915603099529270285930836343663565703830310062466854970211225317024946123854675157645115662459668295655868534533307812258679403921989190214746458545444177847864217183981237985556160052342949322349288488814540285128575660495084067768082679422004861357557481213332934264172261065244830828299675874986367173482188176409984396413905103195339014138511181179645199246635044569648039987675082474182974386256802712686924580749141190772422174605084878828804497843396509652901751055873788139485913300089507224149781442343429414536789256609734999985228098265441232346543353948786737241505591281033293518363537778418439024363927159079288806112168123383218075270718250099860406577381686238451185195659455170251229045399733416228737502978057567601981199364108620246474317044068976346742378664020401866525915909047065800263547663269558847306587681794310488718444220258392699856870498806691560140510308481700856718872092818730797525872735608387786971025386916926394024286006948622588301681735537890770348206735026190170498704297130192200308873459955536816325417131138568318897264409444090191303644208367244842792608834937129939277704001161682884758517830604125841248271625688203083932752349871003834050757874042761875637565439487056599088032340718651207221086036839570171648875537801591276719297198124431754642086368147230853235169009604071080295559722126903590082559484137802299199765742306465959732957024044591535204285476459924329876748051621929562264542450912798021681371436859109107071776649237967291306388052803823657372307309630438138852267617439839415358613520982657009964847512339159588592575761591609342669427207123913561569168320163445181507719841393066083918146856197370347048796823462802686489288177586684440541016036434968359308738532638875884514610757353092455410903341649949264032954015242939677158074725775858348914584120451957166651988574857062157941311865964327485301170059326308065812215688472758841381026972125747176139294199237889354586946613130831571519352414647529300561143820097500883664742386921331942677148805253210366388838248915774017720034157507657573375833822851449678117389386820070566238127736853064912505959359518669146286986676588700502676)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [169926008843412544705917457977810697883955851243410473014883347745836318783462151724608727930756090128887294334620930564392331794,8301547911656361961951776157518549596544499609200585623650140374244041705345398313987532377021603755122441595343972905,25022830042929340718097459858744777544776002293,1661570918507774910399277156690648506822867970249489039840742920027771117996453965433052224126162835104803862530412710645731766191519230588988379,1419776809398700635425959210743555886403786714613585792708522614220754284401493213522336358777848977913700173811935972753086783531997,1628370059471126026589334428021918182617605791276870625,8470237750684675826079345797947289443147497242952265817197294005380968701679620746917649704425329800209644971427474402,8416059992164633417162462117809591974165512601455375828028865101950130834243812082326955088324863041203535857940802531,20743132854902093833824602627962523000692442280511815323576669417905465144613182619914740708355287363938993450065466423880677,1685961440082222559015108236858078910968032254773147787060738221373814829449723499311919151762689885832340778425130657770783213445207745812868075,1425322148786942265144665008841291480759696669658317824646534169090145627861300343125327453887023127435068570108974736064523316341740,70981920001443504120061577751544293160986097303257787319896126971663109509873399213847350482419593266577302159198234192879,51428172663760266407829878791370264906639348131179744770829299,167102904208938280301939752700858507018688439519634244692933746784664753545720755202976635259316757043202891037692430440427125766197575003125,310487145897498437395084774514098815586076756731068448709496594477514483247976042800496202174961767812204658260542694940625330355738618871,56692465099049576553011139859749513138678642530084039720949253820871550640514644128945091544976370503806600486751548336484775254491759744845609910497754670541417471]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 589633688780509983753104087152707845959737054731914811038547389533950762805852776850557117038568638551722848824171503825418176991362047721216264548771012313357000036323868918478111587533901346516742390108586398848667691051012151874867061194416493028284319041896797334224641337158026156174853543278840696463546176613435776217696979761909122535520536381924946606998814683321467770649719671615336753146956449453137608377167225747248175508099802361223946826589547200322921466513001619771299212807205162536717139511269222196421827299431258444424639896402237826442421474146827655904374492035876004469776165049939189505749342521949066611060900662937711266580367339982856409795454774605732814579598137859840619935249707164098348620103805639397605047049568028400072810486086106440681947568843558615209513077524459519678442286741205752468501275313302550619939525859884124199082172653314720367093561278132380507180493835371567086060437004138192445269791006449701520082906821024859501456052466620099687736792326234313083019513400148331085000645508819116667345494007087241667590527212563487642731162092068571197184836060001859328709956522269399851481975301002250002059587232255166340199300026963027925850685002118031108054147563188069396957261739368934478261661723197120920682396874011724746904639990924112922231046125257575121651228078248324060451289690046628749912050730275988955937071677834721763970612196850183213532818633047786079909696287625440925551258508884900929704950046397974307125538199146677918154802638010288030356258288463910913083722339009135868543318320531870298102636823604797957870723763383076200769149551514554416294700102922919060204162586305241693346269463804155317104611025633159344230741730771383369595176894216476966474635458441526066934242776218478480201631842428167388050080819884317481113161706828641741979217500789239878560413533719184228375011567162195799875270250703134440742627238950896171532509718602075997931050971872272654280471916227854274421473501328959722583885816202742539140975965410623154873694170642403257850799352044815368785334169671743812577908506498977119608220449011587637754872056795994015230547536484911411443484994385716085003930331445132820117547163396288245748147590848780408592728219779685984057508038052911571913156297800514499459623553939201766764110525684889147398762395508731899655625034533119840752129788978730317709562453426989159083030277350626818884801596320599578230285407707629241797953351812794697475604647879391597017102675914761825446589529312933890574383641939309724927410585159488750463378791304838366080294167769230297063303660510212848071725029474552005278281466472628586123569156011734327821818920780009149219855570669943830921077413657618907207218516388824743740263903983927849542421793971701501111092334182560515812864392621401651337971129122658736617538869971675011423400179060286794318307515624599462780476439175064)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [538763146658901411018479270915846027640824387533766812483553763566226135683826770795431014891873763277075847542378058221726986,2532094848803221293523515061121953716993850790912283511441241393248569615585374940262716672701945835936848186946168663310,68258453331945841859267536139032877423245051129902176287616819023594368258030267139594046689523343988920885238821889879311,309093609473006917516463468887760787554645232818821503257048162513587287063879381084525806324638214484180056376716560,2532094848802872668294868737128536372254760010867889154866982386150830460958743146057959987914177242668170286037691641201,309093609473006917516463468887760787554645232818821531231429155098933068962897405778863918427764807660943386404302200,20742921001393132898671564694556969956537579497486630890244479559574752678471596632296246945731803954761597269329856233057657,516032728571126425656327197358609255069326406759719215187617500368801208200298698132092719493540655776409017955030183876997133027223559056984738573557785545601382985105,290802561378178194116231296032091404755854798304,1419776809398700635425508180473008867668634522931436494025276520365351335768288019829698807343329003807884817365316669796995785928175,2532094848802872668294868737128536371647653747251785889488054303543259332821570537647817307573257824746992617035829194224,1661573151674289071007255297855249338310154876960790376498654815076863051998495549607659750142323485373419892408227460579350178733338817326067192,166738621842256824154597875115956163329332974137815573092216120165827552070914287678141118965442897368632243862024490156545162203975160802815]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1934195884565811561073756563449432281744644865971338831850951369353667516851963434246340679554407924648449454595244506750093661815949812998667034222133913669190110331695809882512188672888394866301496902534225877818474178866585454509129404354905677773069913255525792721962228266153953529435407626572531312710132968159984939129679010762334406449018118647789363761347586516124786075933133209353878430718522757695818723901875589315249348125727046173306834483356011863878233857232963271003138989687235671559062722651171248161417870575811651413205346303345677813284267596278689578098099895864245062852452126923656889355085720751894360942015306196052452072110376125110146605821321983466351207674489194098509428131386824632390994802995390428331776692801997509348805790114360354676391266461206133782565567693849158572751449304077304655693252395840337648778834000004310196326784199917976743745764223333831271704479699916148319643847424191820677830041291352298758791883651624181577183706028727603996636168412246155419019689377017726518654389076385790150027750258099273586986941659977959696347946056815423935376514817478054690800211939062703313282809052371212628762711849880705718743688054851648172703894152971312226944689372516823285574726527936108310696073920853711098084059210203212260351600382974590768780599095986221662893560342174375078782478339468324909314877207044926268960040158292277490894330262290167221808943573625719465386832224144406344093839683831932464150370271921026599839315519352539036813692564136245644312015252557364199244433559429866674403673587343670536980709849222753909393353780043266013746894065462523801687558570549055237811945343058676340575201923476925056176977024787966340132455291776882827841735391630678019931576377319081698932359477129867339333783974804919556758875932849665202156753039800375419428708377167830710259622824128589157020626490909357122952754586913770713383735369644458322129694236386424769832629578623366864324872532632026852161601160594920244300311854575433153597546969673489328944033193448389798730547284946003714195393142204373745641610926803507312535378321231967878381687938369873904468365899268502673321668737850515602751084730074916942155196367899279588716655111215194289456055933313099132929329150917927894460058023173209029369027045523696076197340590372750086905226481859853841552696939440943379715573737519874931136713769828555641477695411311369016727443637178488596595536011814821232947161324554314982838934354823615426629283325668164393354644255604423658625687942637461375759825297676359461762690715607805578967693859297962311257144557533063131323283964140119530516588846737231184925929958364091706105008329763130349907125004302780824490839628913065173288853855035434916884316460628501393001125411654857828112515174384870659404057052089066786815220174837671389262483247045825804505346993645215512091779044817468640125002057166463628942588488430816597597944482751088497054318753545487116)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [37731153500122914735896419541962986762041654396828796784307637021199613079753295189155445538091049995160636206660]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 69 s15 11776 (Replay.Compact.unpack 69 11776 53452970876655891266119273353376528575116643344262265466031457187239083957847621989430024696205144987851288052175265854163166086965337458850341794137264301721317332641930705551065146255931292138408421950259902328861515088949062848911500326491490883034392211494710153310540572188044263481582578450205339567320810974819969446116284768853153561423433235854817866619130744276)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203544637039257124358122633243447366744799497674622501448 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11844
  rw [show get s16 11844 = 3618503004345730155203544637039257124358122633243447366744799497674622501448 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203544637039257124358122633243447366744799497674622501448)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b16 : f 16 = false)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203544637039257124358122633243447366744799497674622501448 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203544637039257124358122633243447366744799497674622501448 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=32 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=97 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b15,b16,b22,b23,b26,b29,b32,b48,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b15 b16 b22 b23 b26 b29 b32 b48 b49 b51 b61 b64 b65 b67 b76 b77 b78 b86 b87 b90 b102 b113 b125
