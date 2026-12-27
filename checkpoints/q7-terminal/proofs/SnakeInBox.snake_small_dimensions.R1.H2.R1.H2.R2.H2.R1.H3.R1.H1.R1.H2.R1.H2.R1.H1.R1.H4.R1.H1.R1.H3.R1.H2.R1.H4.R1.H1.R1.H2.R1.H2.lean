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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 4325663) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 56628540203047))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 4506053)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 42548682827)) (.fork (leaf 4587997) (leaf 68727329300533))) (.fork (.fork (leaf 4309325) (leaf 1228109365533442170262822191216)) (.fork (leaf 470490374939) (leaf 97318524526761))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 139104396091565) (leaf 462973264647)) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4588023) (leaf 72018749857795))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 121510599237829) (leaf 65427854876711))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41233498071043))) (.fork (.fork (leaf 4473269) (leaf 52232641437727)) (.fork (leaf 41206341687) (leaf 57236277)))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 4522455)) (.fork (leaf 87421576536091) (leaf 59930162339885))) (.fork (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 4391265))))) :=
  ⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 127007486173319) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 772530199529286403885239697432)) (.fork (leaf 440421933773) (leaf 66528440279127))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 114908697043081) (leaf 54860307))) (.fork (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 4391291) (leaf 57731273482311))) (.fork (.fork (leaf 452503003883) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051)))) (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4506095) (leaf 467537224469))) (.fork (.fork (leaf 67627146567755) (leaf 119307817394325)) (.fork (leaf 460020114175) (leaf 4227425))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673) (.fork (leaf 4571533) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 44535523155985) (leaf 140204444672183)) (.fork (leaf 4538837) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 25840603766799)) (.fork (leaf 42817151055) (leaf 4506097))) (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 69826438094895))) (.fork (.fork (leaf 4243787) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 58384681) (leaf 97318390046765))) (.fork (.fork (leaf 4489723) (leaf 1158785629363652716748094996564)) (.fork (leaf 4325757) (leaf 119311307448517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 767577832769376733023948816406) (leaf 110511187370119)))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 119311441764505) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167))))) :=
  ⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 48934106603593)) (.fork (leaf 128108608430249) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 53926305) (leaf 139104664330421))) (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4424185) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 4227337) (leaf 134702591025205))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 4407791) (leaf 57056031))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 96210421899303) (leaf 4440533))) (.fork (.fork (leaf 4587973) (leaf 66527500754985)) (.fork (leaf 55614063) (leaf 31339772813353))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 88521357598865))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 1129066605497276867736515969096)) (.fork (leaf 69826438291535) (leaf 16480603444543774819))) (.fork (.fork (leaf 56548065) (leaf 4374801)) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))))) :=
  ⟨⟨⟨(monoC true 5 2 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085573265) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 4473317)) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 4571573) (leaf 623)) (.fork (leaf 1178595087991454503741959667804) (leaf 92918464454791))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4358513) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))) (.fork (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 444985893593)) (.fork (leaf 44535388905489) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 457201197817)) (.fork (leaf 647) (leaf 55528894341157))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 4522451))) (.fork (.fork (leaf 50601672770) (leaf 134706081079523)) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 4407767))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (.fork (leaf 443643552467) (leaf 44535523123217)) (.fork (leaf 58022805) (leaf 96214716899371)))) (.fork (.fork (leaf 4211071) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))) (.fork (.fork (leaf 4522497) (leaf 136904298930329)) (.fork (leaf 4432411) (leaf 4456905)))) (.fork (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138)) (.fork (leaf 95117218521101) (leaf 631))))) :=
  ⟨⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 437334549187) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 69826572574823)))) (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 4538777) (leaf 124801482776611))) (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 53332287348809))))) :=
  ⟨⟨⟨(incC true 4 8 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 132506789388457) (leaf 119307280507029))) (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 655) (leaf 53959077)))) (.fork (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 99517816021045) (leaf 583))) (.fork (.fork (leaf 101716972740661) (leaf 4522457)) (.fork (leaf 4210975) (leaf 56908557))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4587985))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 138003407855771))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 105015105871919)) (.fork (leaf 4432411) (leaf 16079778123998781467)))) (.fork (.fork (.fork (leaf 458812007165) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 4440461) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 68727329169461)) (.fork (leaf 4342093) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 4309265) (leaf 54532587))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 55401045) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 4522421) (leaf 69825364418591)) (.fork (leaf 615) (leaf 4309361))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (leaf 4325759) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 29140078370853) (leaf 66528440279095))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 54430456635395) (leaf 129208120270947))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114909770817677) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 4440531) (leaf 44535388905541))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 53332690001951) (leaf 965653078595662189055595044870))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 4260193) (leaf 45501833335)))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 53331750412361) (leaf 58006419))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 53332690018385) (leaf 639))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (.fork (leaf 16480616639220310139) (leaf 4292939)) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 4358525) (leaf 51944013910)) (.fork (leaf 87421443301511) (leaf 454248047345))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 629) (.fork (leaf 4210999) (leaf 110512261111943))) (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 445254361817))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)) (.fork (leaf 4407799) (leaf 58383297))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578889919) (.fork (leaf 85214231765019) (leaf 136905372803301))) (.fork (.fork (leaf 88520954929301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 131407143362735))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)) (.fork (leaf 4596271) (leaf 61029942616163))))) :=
  ⟨⟨⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (.fork (leaf 4571537) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425)) (.fork (leaf 85218258313243) (leaf 67627280851043)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 4505997) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 140204444672231) (leaf 473980461859))) (.fork (.fork (leaf 4440493) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 53582199)))) (.fork (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (.fork (leaf 136903762026697) (leaf 1129071441495734758279361364040)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 54680061))) (.fork (.fork (leaf 132505178595473) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4268551)))) (.fork (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 4391281))))) :=
  ⟨⟨⟨(incC true 21 42 8 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 141304224751809) (leaf 119311441764553)) (.fork (leaf 812149115899509319876720771140) (leaf 56351433)))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 4325689))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 69826975162423) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 99513654550581)))) (.fork (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 132507191861423) (leaf 4489627))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 54431396159491)) (.fork (leaf 990414902064898750246649135120) (leaf 4276563))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4538835) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 53002939)) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 66526963769417) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 62128917192783) (leaf 475322802985)))) (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 66524279119913) (leaf 53746059)) (.fork (leaf 138005152948451) (leaf 40133315338245))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4473289)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (.fork (leaf 58384695) (leaf 103915459813421)) (.fork (leaf 1158778375661147563935220793428) (leaf 4440517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 100615582834823) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 80823165411331) (leaf 62129856897103))) (.fork (.fork (leaf 16512158879041675419) (leaf 4571545)) (.fork (leaf 56498907) (leaf 4227345))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721)) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 44025258081) (leaf 57826173))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759)))) (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573)) (.fork (leaf 463107498759) (leaf 58384657)))) (.fork (.fork (.fork (leaf 72020360470531) (leaf 95119232573485)) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 4555189) (leaf 69825364353055))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 4587991) (leaf 120406925860891)) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 4473271)))) (.fork (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 139104933028021))) (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 99513654517813) (leaf 141300197744801))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 4211027)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)))) (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 4374793))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4407687))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 119311039013063) (leaf 62129722662957))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 4292961) (leaf 679))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34638307647519) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 475188568873) (leaf 4571565)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 56695539) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 4309289)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 95118829920301)) (.fork (leaf 1158785629216065251710269030484) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 141303419314385) (leaf 138004750229731))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 4456951) (leaf 127004935774343)) (.fork (leaf 478275953455) (leaf 132506789388489)))) (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 708149458509379421723259224078))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 1148880900271092483464258715728) (leaf 4473337)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 53332690001999) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 109411541508227)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 1163730740281207899548793618518)) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 4538765)) (.fork (leaf 443375084243) (leaf 57990033))))) :=
  ⟨⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 3 (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 4489713) (leaf 97318390276241)) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))) (.fork (.fork (leaf 61029808201775) (leaf 4211019)) (.fork (leaf 127008827564131) (leaf 4227369))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 58384671) (leaf 4440571))) (.fork (.fork (leaf 121510330671253) (leaf 4555237)) (.fork (leaf 454113813233) (leaf 42334217674757)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 1178586625400023222798062420060) (leaf 92919001325703))) (.fork (.fork (leaf 67627817787491) (leaf 822053844696854088489839919116)) (.fork (leaf 4424089) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),⟨(endC h 14 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 140204578889967) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649))) (.fork (.fork (leaf 85221748859011) (leaf 30239724216359)) (.fork (leaf 139104664461493) (leaf 123708011454617))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 64328745918563) (leaf 46734412161093)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 4342101))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 4587987))) (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 4243781) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4260209) (leaf 62125695688749)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 69823216607263)) (.fork (leaf 53331750412305) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 69827109511223))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 53332555702301) (leaf 4588033)))) (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 132506252353737) (leaf 137997098901595))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 118207768879239)) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (.fork (leaf 99517815234611) (leaf 119311441666201)) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 132507057823917) (leaf 56515293))) (.fork (.fork (leaf 4260113) (leaf 1105924)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 4555255) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 48933166964745))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 657) (.fork (leaf 980510172086854270676569718796) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 4325663) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 56628540203047))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 4506053)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 42548682827)) (.fork (leaf 4587997) (leaf 68727329300533))) (.fork (.fork (leaf 4309325) (leaf 1228109365533442170262822191216)) (.fork (leaf 470490374939) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 139104396091565) (leaf 462973264647)) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4588023) (leaf 72018749857795))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 121510599237829) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41233498071043))) (.fork (.fork (leaf 4473269) (leaf 52232641437727)) (.fork (leaf 41206341687) (leaf 57236277)))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 4522455)) (.fork (leaf 87421576536091) (leaf 59930162339885))) (.fork (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)) (.fork (leaf 56318661) (leaf 4391265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 113811198713999) (leaf 124806583574659))) (.fork (.fork (leaf 475457037097) (leaf 4588029)) (.fork (leaf 127007486173319) (leaf 54225993848)))) (.fork (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735))) (.fork (.fork (leaf 43219853397) (leaf 772530199529286403885239697432)) (.fork (leaf 440421933773) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 114908697043081) (leaf 54860307))) (.fork (.fork (leaf 123709085524113) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 4391291) (leaf 57731273482311))) (.fork (.fork (leaf 452503003883) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051)))) (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4506095) (leaf 467537224469))) (.fork (.fork (leaf 67627146567755) (leaf 119307817394325)) (.fork (leaf 460020114175) (leaf 4227425))))) (.fork (.fork (.fork (leaf 673) (.fork (leaf 4571533) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 44535523155985) (leaf 140204444672183)) (.fork (leaf 4538837) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 25840603766799)) (.fork (leaf 42817151055) (leaf 4506097))) (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 69826438094895))) (.fork (.fork (leaf 4243787) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 58384681) (leaf 97318390046765))) (.fork (.fork (leaf 4489723) (leaf 1158785629363652716748094996564)) (.fork (leaf 4325757) (leaf 119311307448517))))) (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 767577832769376733023948816406) (leaf 110511187370119)))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 119311441764505) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 62127843418129) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 48934106603593)) (.fork (leaf 128108608430249) (leaf 106115288719541)))) (.fork (.fork (leaf 43756789853) (.fork (leaf 53926305) (leaf 139104664330421))) (.fork (.fork (leaf 4538779) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4424185) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 4227337) (leaf 134702591025205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 4407791) (leaf 57056031))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 96210421899303) (leaf 4440533))) (.fork (.fork (leaf 4587973) (leaf 66527500754985)) (.fork (leaf 55614063) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 88521357598865))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 1129066605497276867736515969096)) (.fork (leaf 69826438291535) (leaf 16480603444543774819))) (.fork (.fork (leaf 56548065) (leaf 4374801)) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 1119166711812874212685653246020) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 4473317)) (.fork (leaf 453979579121) (leaf 42334217707533))) (.fork (.fork (leaf 4571573) (leaf 623)) (.fork (leaf 1178595087991454503741959667804) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 4358513) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))) (.fork (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 444985893593)) (.fork (leaf 44535388905489) (leaf 100617059377319))) (.fork (.fork (leaf 58203051) (leaf 457201197817)) (.fork (leaf 647) (leaf 55528894341157))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 4522451))) (.fork (.fork (leaf 50601672770) (leaf 134706081079523)) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 4407767))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (.fork (leaf 443643552467) (leaf 44535523123217)) (.fork (leaf 58022805) (leaf 96214716899371)))) (.fork (.fork (leaf 4211071) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017))))) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))) (.fork (.fork (leaf 4522497) (leaf 136904298930329)) (.fork (leaf 4432411) (leaf 4456905)))) (.fork (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138)) (.fork (leaf 95117218521101) (leaf 631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 437334549187) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 141303956250817)) (.fork (leaf 76425118900227) (leaf 69826572574823)))) (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 4538777) (leaf 124801482776611))) (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 132506789388457) (leaf 119307280507029))) (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 655) (leaf 53959077)))) (.fork (.fork (.fork (leaf 4211023) (leaf 473577759523)) (.fork (leaf 99517816021045) (leaf 583))) (.fork (.fork (leaf 101716972740661) (leaf 4522457)) (.fork (leaf 4210975) (leaf 56908557)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4587985))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 138003407855771))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 105015105871919)) (.fork (leaf 4432411) (leaf 16079778123998781467)))) (.fork (.fork (.fork (leaf 458812007165) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 4440461) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 68727329169461)) (.fork (leaf 4342093) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 4309265) (leaf 54532587))))) (.fork (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 55401045) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 4522421) (leaf 69825364418591)) (.fork (leaf 615) (leaf 4309361))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 141304358985975)))) (.fork (.fork (leaf 4325759) (.fork (leaf 54494462076) (leaf 457066963705))) (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 29140078370853) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 54430456635395) (leaf 129208120270947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114909770817677) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 4440531) (leaf 44535388905541))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 53332690001951) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 4260193) (leaf 45501833335)))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 443509318355)) (.fork (leaf 53331750412361) (leaf 58006419))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 53332690018385) (leaf 639)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (.fork (leaf 16480616639220310139) (leaf 4292939)) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 4358525) (leaf 51944013910)) (.fork (leaf 87421443301511) (leaf 454248047345))))) (.fork (.fork (.fork (leaf 629) (.fork (leaf 4210999) (leaf 110512261111943))) (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 445254361817))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)) (.fork (leaf 4407799) (leaf 58383297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (.fork (leaf 85214231765019) (leaf 136905372803301))) (.fork (.fork (leaf 88520954929301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)) (.fork (leaf 4596271) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 802244386511814691661852196868) (.fork (leaf 4571537) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425)) (.fork (leaf 85218258313243) (leaf 67627280851043)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 4505997) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 140204444672231) (leaf 473980461859))) (.fork (.fork (leaf 4440493) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 53582199)))) (.fork (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (leaf 106114751766697))) (.fork (.fork (leaf 136903762026697) (leaf 1129071441495734758279361364040)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 54680061))) (.fork (.fork (leaf 132505178595473) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4268551)))) (.fork (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 4391281))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 141304224751809) (leaf 119311441764553)) (.fork (leaf 812149115899509319876720771140) (leaf 56351433)))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 4325689)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 69826975162423) (leaf 136905641074869))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 99513654550581)))) (.fork (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 132507191861423) (leaf 4489627))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 54431396159491)) (.fork (leaf 990414902064898750246649135120) (leaf 4276563))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4538835) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 53002939)) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 66526963769417) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 62129722466349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 62128917192783) (leaf 475322802985)))) (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 66524279119913) (leaf 53746059)) (.fork (leaf 138005152948451) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4473289)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (.fork (leaf 58384695) (leaf 103915459813421)) (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 100615582834823) (leaf 42414448713))) (.fork (.fork (leaf 110512261177481) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 80823165411331) (leaf 62129856897103))) (.fork (.fork (leaf 16512158879041675419) (leaf 4571545)) (.fork (leaf 56498907) (leaf 4227345))))) (.fork (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 62128917192721)) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 136904835899593) (leaf 55990941))) (.fork (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480)) (.fork (leaf 44025258081) (leaf 57826173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759)))) (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573)) (.fork (leaf 463107498759) (leaf 58384657)))) (.fork (.fork (.fork (leaf 72020360470531) (leaf 95119232573485)) (.fork (leaf 138004481400955) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 4555189) (leaf 69825364353055)))))) (.fork (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 822053845287203942044074016780)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 4587991) (leaf 120406925860891)) (.fork (leaf 119311039013061) (leaf 16512123694669062235))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 54319569))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 4473271)))) (.fork (.fork (.fork (leaf 43354087511) (leaf 440556167885)) (.fork (leaf 29140078338053) (leaf 139104933028021))) (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 99513654517813) (leaf 141300197744801))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 4211027)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)))) (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 4374793))))) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4407687))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 119311039013063) (leaf 62129722662957))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 4292961) (leaf 679)))))) (.fork (.fork (.fork (.fork (leaf 34638307647519) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 475188568873) (leaf 4571565)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))))) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (.fork (leaf 56695539) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 4309289)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 95118829920301)) (.fork (leaf 1158785629216065251710269030484) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 141303419314385) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 4456951) (leaf 127004935774343)) (.fork (leaf 478275953455) (leaf 132506789388489)))) (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 1148880900271092483464258715728) (leaf 4473337)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 53332690001999) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 109411541508227)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 1163730740281207899548793618518)) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (.fork (leaf 45099130993) (leaf 4538765)) (.fork (leaf 443375084243) (leaf 57990033))))) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 4489713) (leaf 97318390276241)) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))) (.fork (.fork (leaf 61029808201775) (leaf 4211019)) (.fork (leaf 127008827564131) (leaf 4227369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 58384671) (leaf 4440571))) (.fork (.fork (leaf 121510330671253) (leaf 4555237)) (.fork (leaf 454113813233) (leaf 42334217674757)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 1178586625400023222798062420060) (leaf 92919001325703))) (.fork (.fork (leaf 67627817787491) (leaf 822053844696854088489839919116)) (.fork (leaf 4424089) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 140204578889967) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649))) (.fork (.fork (leaf 85221748859011) (leaf 30239724216359)) (.fork (leaf 139104664461493) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 64328745918563) (leaf 46734412161093)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 4342101))))) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 4587987))) (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 4243781) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4260209) (leaf 62125695688749)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 69823216607263)) (.fork (leaf 53331750412305) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 69827109511223))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 53332555702301) (leaf 4588033)))) (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 132506252353737) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 118207768879239)) (.fork (leaf 633) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 437468783299) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (.fork (leaf 99517815234611) (leaf 119311441666201)) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 132507057823917) (leaf 56515293))) (.fork (.fork (leaf 4260113) (leaf 1105924)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 4555255) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 48933166964745))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 657) (.fork (leaf 980510172086854270676569718796) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,2432231888811823125,105665760641232717844502,127596536630518583344,8451416384296690532723298358,559878120757257931113495510918467670,147384471649,8212023098997335974059544682,8313575523995877288760840308,4476666848432160529054060122230,4476666847251496850742610890871,4476647504438383016675815592056,36775956601,38923702394,40534511739,45366939772,49125494909,51273240702,52884050047,53420986496,53957922945,55568732291,56105668740,56642605189,57179541638,57716478087,58253414536,59327287433,59864223882,60401160331,62548906124,64159715469,64696651918,66307461263,66844397712,968393193514091224862865,1901354979475,1907260625044,127989809984170758294,15624128417435809,15575371702440098,1038482444534174224814245,303476245283290184458277061,7988687628969708264399933645,1761687081166,120541450448,146312696018,125911208147,150605435092,148996395221,145238757590,147384996055,220668398964794982996089669171242471643,281811264703101614960239757234191732956,117857095903,133426352352,114098213089,534159084458342847323479394081673448,118260847290719539434,103009051139467647226091,121467608145554378993,281815159004974887521045105129060307187,244597424051107799771622916636940865781,252573684006177816238196290913606439158,8153984033592630577723019513,4482700129461215894136961126892461297915,8560440773122258826367439104,281815158975264327168581929053797486849,148461097218,146850484483,125910946052,150606221574,1840079802631,3644632100508856551023087980816,328339924373105307060460657119346495761,15324652449206552,1797660381467,1803565961500,15320253865824541,1031704150026294503215398,145237709098,1798198038828,1798735696178,311057201673539447808240220712296157492,150605697333,126769088193474859319,133427401017,1846523040058,1852427899196,121503641340619854141,1834710438206,15223485031092554,14682453367886156,145239019853,125910159694,281811021314183953288591506789509632335,337644682622688423273093138116352282962,121467801659600867667,15421421283807573,148459786587,90883169999931904959462377642080670971797661992486485494625024256086368,123125328636371276129,15131114779873637,69235813989854400959545846600039,126764729727234609512,4721985020816235739213540194724495855982,32129357318943664109058115315831151,88066000847858773580431274631656733483131696583024,3268289863133344097525284802929,70581075010332554258768285503861,1051739546661867618931065,567179788214572678761046820105851265,147386044802,4615343940339763719919879950726,309730488805481682230601140518833459591,51686558983757470423317488720398697104027657760684643088953557293327978891,124300595596,148995608973,123954087878666981778,15025548778312083,3486193907448872446047302980002,148458738083,114098475428,673538884179569152825198728789557203114784662812889513,69927305056287634861903425376683,122296565148254540205,135573836207,302758886349308083830775387800862358865459646899,127161046494980149685,1051739115552189626388918,8398524109233535368553402807,8345329897430965788102201784,978428438462971334726073,126372767029025149370,991415198492441991811515,27585295333006009325259093646643644,38682441475266792854423040603865357403099590,4692738435204877347167925724912043528652,1051738754028333201691094,128386126751916298713,8451413137669663191098036700,303082807403047359047644272564933759453,124299547102,45110495644783211040979675639321055,1041729071504341245628900,121503834854666342886,126764681347112178151,123918058929422537193,4971874301383395579727426818538,124314230557874655723,8451413137669733559842214381,244591987919667144500475095206665294318,121936281575574475247,150607008240,127161042247548441073,3367337155829698736964179202546,4736606528769869814110629977566932472314,2439272292007333915841851488161085662433788,69235813985132034476676201386494,1901355045375]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 76356394838184183832084759793855202071702520574858637127176893897731559730973653403926205239066304277511274165181412932087261998015045695434066910832048439353907794500169536091857781679412044581515745002105709714202802393985373038490536208483626087201317928164363806347524280112260112656638126223223560010320483566298373686840760344562644823185016029074879856868820513043144068373967227299633596590539493725153078855002094550896466898772136477525873115786518433499325143309872338218765301913886428719309680360095682778599072972599787086908772476382204389051497535593458650632536216752669126784820660854469081146062181826504630029406322883818728284589536667798625787868102538140593593912443978328298967766302609959443729724227041565282057378399606724205092997153870967812792593917644403620630656516199901199411807234694264743955236392025269039402945700894892559580050760777564198278110685792379777935295246969484040267876920066333889892592485913001081258334223395905618104099785698209294752752547968675314695288215385791825450214097701708672097022630998664613937264424986413996336921171763967754630319315971926190560440819200879993471674354849932834211113972915568152886176551655911296790560891265527268427872186316894659603566605723493239139620588850917093991419543619520311738616497339390116641929552633330068288198617262706353565011725365045556478448319758790832949279814189601136353968941583426166343255675198533696988729107940733627639133522212140432978725428850966151649932980660767213796236167776727514040284057856335671961307619326236956565284792611390236236801328156622615476108453188312010143873299512485604236230604737108282972320842617757327176224550231032039495178166561137983811662316005804252932813606210343883581621307983247138850168071675271457630283039053076663487194137274426078674715251132915981665540318159835367745201034912860743622004734529786563719665390191122732586072932612111074149352840144700749468914118080373238452173995938811374128939529988402070823619824823978070100305971390456702733481599308083019413203744414445158923868109104185014095752721399685397236116300466459226626640828462349617452580647851313901306305627388525500327333443308384350210746029506811259244334096897651705998404362982285635325270355047103666544574115738147258043198102603078563422255634280461913171582174161972069873499470547523386178894549528672722000533992295914234116137472244855742045003959158130747824761414945116967828656015205117248309938628198519368834968631317907561385062043519641086589308040032266886765213951870282473768181721780037355645754611968660073512346775144841578929252920277687607632155830049830701375712619940461736622543579150685918495764835532963638692416707823008960916218074685292808800654028037893169419273639631136233711537199666816320689376409326150481174206187482663818770623487312410136656169319478481461150822902806447416668053123385775389685020776237945889022901044225728622419461130688165576379121279260485876469209314966428273559816139922713472055911402719238984819708316988958415939540269630808984861402900353733196593584673171554980668850925517634262888332158716433423883586111564753360725692832153198822473766685176494025789664948580294984390211830592781583003319048266201205294400499051167394765311232113689650735163506356140122884632151958180994828866511658709609090457946174804316704266795965354730471257531228833194428135716111856758072236263018393267435903224539945850060056189334947660625156758413559736155630740129350053288360595693802056892215960362790965605664635148109220650)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [8533844405090736984523903490,1870148243971,70581075010332608579074835452426,15623750214062606,271179793743935201531046476141237637654,145237971480,120674974606304743963,69235813991036703948119510979104,303082726124846467286565897874597745185,70525661661023181162414181553553287766111602086440,4736615763168766612058005986942802563626,120540926508,133427139117,93181479624075225660707078188822138465730928054835,135576195636,26774078166140795978310241201787446,69235815202176403069772645077560,69235818830280045900932190638651,147387617863,43893531317140859200334999466349129,297767761025218769955777777254577214028,281815078043705989663732045959830704718,121900248380509000272,148457951832,1038482426519775446143589,297762730957926503398663511738679300710,24015571421208787734643801228251755,36997412994932236559293698757726830,1798197318255,142011306609,1845984662153,1038482372476579113144970,1845986103948,1857798705805,271180036934751020713509114522490376849,1031694024579704590013076,8150688126969409379999257237,244597423595527730689330853911855600278,536106195780293407684178330205131417,4391781955832163595748842933038461588123,1363497327545327915715291971399695041450015717509322433007555239,30506011840789485154589468643824298,7932994252280032512285184683,14836409692426928,8207659807780135383183833690955486638293357240,4575714142308980677426222142137,4991683760158820886944415486651,25151445798269497118827035401327293,2432231873779438270,2432231880221889215,128386078372599272132,8156659550091542019687158490,550547271418093397026028773120774875,36707085047618771180560903716504237634589411,4575714142308998702820921643774,124314375698778886913,147385455363,281811264752620426343080500554430124806,36957532869672581889669947427574019038221065,4337971620718603565688125330186,220668398816224042328298307708143407886,123918058931033346832,4912455596463784758257938600721,297767842154853557047076794422966358803,303467979844908465599124248,69235813991036703948121926898457,8451637449356935600889205530,38682441475266792854423040459743572257477403,2931588308253025844315112641309,29857420400348812579478538015904542,27585869709377320450984302746440481,30506536735829361033118351235912482,40891873363221060489675868710015780,37970849813664483375029323816407845,34400759437766595860423767918646054,244591987919674399236038446894653281063,24015403004543931401038843736167208,297767842154864438117323086832750039849,297767842154857184562459473043582358314,38620193939783666787487944146785068,3961659608259324778411347677997,2614616411533125878225601499950,4912437462133768681051288769327,4516285764802221305012859179824,321692972949234104031969997296585806641,4595523601084369933857034867506,2693854246634682870958395888437,236621000826574076888484617188686304054,3644650234838908665829292249911,3248480404358026903089244672824,3486193907448908483640414966585,3486193907448872446047302980410,3644650234838872628229737812795,3644650234838908665822849798972,3307908780684086572791647114045,332327446071478709594743429250420478782,3723878398533908756916214698815,3486193907448908483642562450240,3486193907448908483642564023105,3486156430305742534773857850178,3486193907448908474844321944387,4674761435005335321266385851204,4991683760158784831759117456197,4991683760158820886948710454086,3070166259093691435659924542279,288462110706147077643479683010251002696,3723878398533908756920509666121,4516285765982939033117443494730,4516266421989107470946063881035,4516285765982812925730270483276,4654951975344502349295367426893,4654922961124831598195174478670,4635142517454610866996138087247,4635142517454610866992379990864,4635142516864261006841076126545,4991675297235325671585865274194,4635142517454556817199781778259,4338039320564501984921908876116,3961620920271913868842934473558,3961659608259595000986596545367,3961659605898141536976525071192,4575694797429831507103957062489,4912455596463820795857493037914,4912455596463820787054957564763,4912455596463820795857494086492,3367337155829644687171580990301,27585315112239720600590357585597278,29856974738307892383682901658997599,27585275498158020602459598824805216,28558900489821458297975682296746849,981675065419944215810914,1810011362147,1810548298596,1834173502309,1869611307878,1881960846183,1894310384488,44785719597174923942692205560664937,44461201043516497215909049540088682,44947978874004137306083783570953067,44461379309302662587322272380752748,44785977091124784314196519618745197,43812421430149504133847051557016430,45434994447018386152554990564086639,44786076203709068153779755927016304,44461557650050641426996599906440049,4736716539004507844794726368940751524722,350928766912177922148614973545754596211,578212002633638396551788109022761844,350930876540270651635100593584320811893,43486734183713736334517103643923318,38803245693227757678421519636638503999542135,2874872264247390952104575085562689161171832,4736724327786593931330864671223300690809,350936555694264008684753275828303762298,146312172411,146312631164,146312958845,44217812128272677170821682524656511,44217990394058842542234905365320577,44218069622222537542325996582736771,44218049870799285927118155486925701,44218168734806821381909232891007879,528804429274477479485345816635347850,139865527179,139865723788,139865789325,139866051470,2836760639152245844196677129530331121488784,42269789607494636109080268566762386,138791326611,138792244116,138791981973,138792113046,343618012935360884847644034714212701080,343625801717446971383782336996761867162,145238889371,145239806876,145240069021,43893095480028267547037878207058847,43893650181148394655126076870431649,150606680994,45516064608692549449367529447625636,45516143836856244449458620665041830,142551323559,2891205817859595998350817066719414035321769,144158528426,144158790571,144159577004,44542588175880964269109152603313070,44542568424457712653901311507502000,148458935217,148459656114,148461032371,44867086978116139380684467528078261,148998165430,148998230967,148998493112,45029366006368604359283886634177465,140939727802,140940972987,142012093372,142013273021,142014452670,547221897164575450549104420306555839,126296249811261002689,126332283006326477762,69235813992955435547764557419461,37197079028318962611247370817240490328560583,37197081686774954181079116696912204927177673,123125328637445149643,36962998660951939142250800645802330245305294,124314472455802131407,558093268712135992523297119877665745,127989809983096886226,8615846824533484254498001875,8589250456465924819005477846,123125280256248845272,2480176932285130405614657348061282639822684615185371,36843219267795729181776880734129774940722143,36843219267795768795858137866298572786439139,37436641802315290644273205360380027047351269,554523564621892117937061686239761383,554523564621893003380777224298435561,37436645789999277999020824179887598945276907,2513061522028126118566963567901709318518866700243951,37202557447264359055945085551459665806038002,37676208563995606032046658723027135664067572,124710789224084607989,125539504332078912503,2529138307691264576000561922814405241097412495381499,125503519518209741820,125539552713275216893,559883448880202563640854248673842175]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7130982230605709056650424920607069880038807509774447950135896673724004762201109078903695427065027549402296510816809727231360679799864561965343379230014576710485548404258540896640461721447376596526170071425321215274297993272902079773801546709754961352809383520829040943524560215301610750429680497098308428014361363202476553801854807200788641287173418170329628864306306567849016697928324708967393800593808722688782260258076247368794689425625175711806675565010671082858329436802329152370447449927754231811728817196023092986882694590455533845217116359187808918560331456370091615910044112858316578796453143789236660398885849673635970500486757879260924520246440983267876305771705525696566135025194225241587921557694231331870476359416019011881467853257289811291886479279165547835142337936360228521136657645533263234909903245152081349910553372481195929270068895542362941136107098779287014877842244988352199231751887891004743474574101566940668455797171699668018200600874007404680994819097862127363059588193418120097571038428335739268698072393420948767937887173969712283355007205967365717011729189508077867617194880951397592193803766145724703811431778452571326264748663032127950999191991493374122914514058813301369692534428415885054548879058947166082548205564631008773899936931675501173543056714906492999182839363747427893442314412341770562625225741890835460629143541058011588595390021610459753267347257840704335231002861032065383056918200594236004529413859170960812815129449585505432803528462165983588047679551292029083981553191084862375129216971724038924329851428699973125364385861581284424325393637611049798938132227921060986486131474791949574321254074832572699266610235534177942267735478216473045116177580757499046508509422900043504432817740498989224380955671428827661749444802887433032524775902454338208238556000247910180633107510989226174143601707814928822618227249134467559584311694682909882266230087654788373772287800276258564481720185788938802340509969948921226848781743700319045154590810314108638427542766082836930983395791270979326854364679948050515222090732694800582288465659239096054929236134422899116541204488094019920722936151250248369574832500261751792693593985620879705354893769183071618768061139251122674034812110155805643373883797213709784878128885406837937559216628964219784493284925520858023602025687167497873955377315542536009219839877984747994667417835841822129296826581596558057054789397076934195910932699422897877735614782714856857721365950971512987706293704809399627440548894342623183580759423230794050454866671273204286942951175999539863592761915195618977432936804681328093010971457884526172851528464844281546847222307728032962633326123633388644112121067066130656174172974557693661230847385787188291435638762839867757441656378315106725855894699084363876084770917690494945618904179906401038283899824373593421591393983698913462101201092351177146182441549448979832739622408911638993215662036829494885194748320966317046418318264035710770650163193655133088617083357162546020198552474432821694260715646568693829637284530060035713603929751983224853385991697801386657771624336111653782823314646298296178543411406900139072753593315395205947397376593419108043895961862285728276434624987982958179551043439351609687338426823729545502234511986150368997965560488253846063661662806021086122374803139048681204797174866537896796409786897890955631827083014551608552239577521492323020352138780750761327557491274555078799477767729046196281397718380709512186548988552627551187508962210864332834549555233896758366594925164062277924270928062640726502837342430919122211244994848871628801697195674071386730509955791508197424549345088061574441289977977541624576117978615208194590987026908306614554861088373718596800932194045981153635538073555194543807776101295398500216978332109349002503713569243237014161048942329466900335450142943700469551077197459480345770461874924692481060797917793749749)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4586521565253371375722615702271308928000,127125013299914675202,127989761602974454787,8533633080181671171888518149,121467801658526995463,119053577583770801161,8094992082995823901033993230,120711007801370219537,543652193074331871110774166021542931,546977864466101128652334401276974101,36472992052585609469737219363277668569781273,3049092192575986951805936803254530428998683,2967424424514961720574726897470906058249246,2989202495997901782236382872346539223782433,3010980567480841843898038847222172389315620,3021869603222311874728866834659988972082215,219333248505396126329505793352906413097,4476666850645769824497083454507,4476666850645913948481252332589,4476665639506340921022762554415,368212706992155906232803714149001892913,362231181011123784804736582377740342324,372865004977403111787967038859983098935,367548092994263448296351810618861720634,38620203875945421084112486671422527,34401264526975211570229864595395649,34401264526975211570229864594412611,281815159004980933183323050757121479749,34401264526975211516177872167638087,34401264523347696187571036261454920,40080557174451331428278888808518731,297767842154864438117377160818630595660,297767842154864438560189097180766671949,26773998937976510772478590708946000,26286993318060046824709804441834578,40729594281769217737377141439009875,34401254644007079032566122948039766,271180036934749811787599425701745005657,3049100169323353699370675084865398802060379,2967432401262328468139465179081774431310947,2836744687442572381413774947629590805648486,2989207814126987973786964487987984642774121,4516284557057119418480484127851,1388512248159575844715641113946952346637421,88065688626536958410237262300772928968253761655919,10036511483484046948331575524453197136712701043,6309394407196956838783873134814294080081501191489824595819526034822260,8609122227331922005555764452183535065703126137,128285350109823019194969492106852177021,220668399459952862018772237913366631551,69909253375505328485190044750980,8533844406189608695457748102,69691375927705657841269740213384,362234264541587750314951799998160934026,1051738321682768973370514,99063600275,38133128897534620452421466362975380,37808897559263049245764245520979093,8424816769656296485252338839,8615847119681389467405227167,29856974733472189069246165476152481,37676167357846408985991951975493048373187749,565232676908339335781865885956936897,36711272116292281423747613085115087335822534,34401432883192891425335827228759241,30600755633355940208287539752824830126945647043871465400009338703879653777072024458455,35977481769942399244793050367323744371840217,281816538684202956582497904731472631002,281816538684202956434923952141796218075,1051739150345117590459613,8315993670693051880072975585,28558900526089675608296515823441128,1017796322570415821774348220733730021187127873902843113,985574056089770304439594369315493324264688,2512330993944686094101085200784684294165740017259761,300739710484288531277291737538220368965737846006,2529137504548654726158867609034593132322041760945408,40242687687381390667784776989447426,1048517509072986083398915,559878120758468183801602772959040777,1393962083591657975272665940582864705295627,36472992052585668895694808339989382037312780,559878120776602071095822210579633421,2439314167962716772951626198374783740024078,565394975812547989158280073147684113,8424816769656296485252338963,8478009210553350222332925206,22068053988433535958433386604139799,22068053987224314990913578076607768,4645012186074787019535572800797,1041729107541934894617886,1048517509358860717888799,69909257002875335211928843457825,35992595757355259388912965914219192873227554,576495772315336434556851234006439203,8507248038050211569595913510,8507248038050141200851735848,38803245693227757678420338630653635521320234,29856826167367962137818616701556011,93546453385868145615297075396640019069253812491565,40242836263157024156127160406873390,27585225986601521151303505958016303,308768000409546273543840592496211931698878584115,69909260629505039838295317288246,314843837351978237638979516203714151139171603771,38803245693227757678422257308210083428472126,22068054025910384210657657361929535,368199765975164748620282482961357054984145864870696258,2967432401262328474184832146917868686906692,28558900489821162933902118877107525,570911811031785120832488057880515912,570911811031784087796805531636143436,4209305654149688762115236042061,29856974740725743986883362989512014,358907218764032633552238636511575151951,2603980011265027247874289103612081790124677924918611,3307929330356966651036255098198,4736714105253993813023297030399788979544,5258924046067044544291307787609,281815159004980933183323050761953776986,2967432401262328468139464476502626952713563,220668398984575424452448896747565356381,38803229741518044597930287319503132826178910,317876058045839864891368178683899636210820617567,308732627313795936816876553270667885396766070119,7879799745329557749259933032,120309333018770789116161411038318925163,65442650849135046295003922011501,128285187791122649653792648338102818159,271180767418438420582623331999615292786,34400759437766595860423767918613875,4199311454657918706149969073526,4480842665448808917748564274108157760887,359572968685790736892893469039371949433,2967429076082324603288062675563905038325114,70525617059532784101078759544995407638872422356352,35536663516926800410136914683991425,91513081905376297706203211578211057642786008427562913288848609550374275,50309848824286845088148434454692418353976674849812409817086946506127753885620737416,11182308758318382635477957915395671665306306704912591623562,8609122225337674333951574607970674652257195414,40323728131241499334022461970912663,34400957517845468795921689612588441,6106192650954706691718751085419825911500346727732819891614,359574915797112685091926811352596944296,34400957528725801172453352184944041,8615833542823565050775147947,27098418445551609776146908988249516,302790409756199321472678573503670126206957753774,36707063115356840729449000803687743008904623,281812644075321763204773898692937881008,2464382518668588766438062217658875097317478576002482,123125231877737223603,271180037251692689122361962511932855732,2521395088601176248318687021396449200154801662072252,8369199392813455730207987134,8451637450077722649916708295,27475666088649987499773804012525678503623673461219779361598677866568564240256788917672359335377,20655284647200251009810854639005495208840503657109067221,6242676730372923840973597507753927441037613164395626721182754474249428568413662,40242687687381391082118141999289823,37484279964356260222635596507977184,24015403003335005581428613681812962,173086936721102476723399191274286866193139825959482280023526,281815159094112616011870430549858424297,69907498015659915682935819310572,69235817621356081910089396622832,70580937397474190655024633320950,8533844848983805534307718647,173087194133193652385555768064888799612925465190351770359291,578199720744023778564972719035749887]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 176931570491720596682896936230237182016756221818406526674647028791506780656990600811964013895231857607474922434284582603545659067075157620201198448086633851202536380427474194430774463693254210605248080923594221344023590672164113800815865485855016797126428586293367494743707417843431032989183044015944318105545988040703860471415318432455412905732242023983152845832430508727377685544987444872878517060800813236234328402230678273925769831777871521420694685127978284109418715316444399730763148550669605891555659277646270712387255752837873902695276610436437582045685450319862421346865013402802635003005934204589422597819881484355830616818103983689132207991286479284721583186234680067940149198937009778589885256970888468212661066437903269445575609004777646083275947842377975471677448729579101994440121889157845667750742342240052843449228459387048706427996439222376192500804318071127247606537480587355458100058885701156001859626720429986579995117774526826614141743934058033263749046846078566897612145430269229453642009687032246821769177171480110992828867000869821543830561630290981548323877768977149108493655521636570219336317929657770375055342646419987743762393523924066095388541154497311344122210534501785041253089006163727929268679322637977040925273083890011421404257370825018992792745011137630779086956780333646425553193663629540375577767687061417400615709879098134252169273164832808791934392910627634764741989128568195200440667989860524209658606365776849217312437325459689017556326749722787783979167432580409234725075674697244895300206182111580564601678804099310288512512271980585683553050729360923959823140027212380629361695802783021397256002363336277169314556296858445708289737286881535143533154824232683886837494635416714695235864897247580333302336448910913396037333285042934612327544446451484560388048093238264450056753996261488427529783981457198896653576887419791726549264864244023564837434914712776166589133274780621276776993449296941779313138089103754344182480927528535149043880264066267615592020329159624624953332114150211592085754802838483645573325224365615512280800648496772721644196719517495660396317066598185652773450786973196273175448966750073081716949484611950057702719232202908033421961251069471966430774856125289354445538077275951232714253132041377010036781867079041318503768651444824763720166556920017701089019364895256218189054875895384422824995362072150937545574872251519232151989954028355877470343262461006272181393792516375871499333260463270408266837411952143653147709945835149498409267892662121533150222478559714316117158281155612673651973372575134155145749523728726393294135216485900986669154824366908949816739340179257782820694229583505544434354927248238034631739489004525658290691165390691781217382032069444184177380165536111642757561291094476440909258795858179217756804964985661700193014472025498432136531512800606596779505833149605793875633263259316042193873319203912800787072297479681406248133550999772520323777898322659730208730640378903906479292070008959898077944031485178848942052079267480186828370005362220775750097617256967187600565937333569245603132476005920102179171732934050598279262313674905804836210391042726359264619568978251666328488845284489315217857246139550013682940224132644083190220886657015375120633717592385858253345412889854581543779077018124823592281251227277006549214959535797001390125677074878908282055672955537455759310603187416146362269030315368150876047340817159376107263499555132741108494067122719723556901962190612502693215622267888209133942137829243416215577)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [70580937397621764607614309733889,22068222383337875112896821497042471,1676255429109109260498482363024176711849967727086376491,28558593474646053281832041209370240,37484091780545179706202222147901058,413070661285370273816946953165609005046617569953317658367894853253,34400957516636542976307060436866792,32453915510864816127593618721707753,29856974723800044570495403303638762,398259111376151937209413002426198121488572107966522694944082106093,29856974723800339592255804840253168,323754186267364184634189503138268762828205587241077714175521518132843829533128379332249828597535535501561354863557248066481400273759737644,1200343727941772671467634082155428746525711697241708339,2941500292524812669680147240769,13364714111732348604591701054101844184423554263557134718820,24760783574215558308850974416305888197083342767177340806098940121768124507004109557568979438246176928988238975082121310003247381441779573,307072032952570814113705351774661449600,6566515016796149977114398034269435574026582805993700438756192619030807507462127691683518987256997290117307761113938960324301746484738015556069371576989946883444610013183]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 381985806866767347733043701099117720788861237017607744380233539368265498694722094822583140496450480255186486817678738432400583721512578840531126035282152607633913506586533833122150889657808227019345667274744766071869494043866906967765007405356621745987664386523033741004228428950179180141852677255646861257543109852421226056867273037161464345761967461155603626084284893604440162837888710196668111267656021280286827374761422256036559189375006486450577108531037405518116964877125351144477872430833320508560076749947657947083582308682826502212563335677432293445664663558631960955701867114984388282004090121387483375998045573266291420127400511165745967604411448913186726257441257204053375310304217770174131227049472303779823331266548212388148320864495395003787848391675571573023466714985302472177894497673928169123286502510815783003220642849634010712713118724425217915598254494911786550943824731094659648040574299304803011619004849171874931740695759210579120701172046111966011313817974966483964929279827783201019370154793949494807192480319761218825350729827708863417136545349899419979134477418223656129100482969580096561814692154458775100754459026080914066368056314770135553521666474109154780295766173555954618059741698932533602504055957469466238305131549114031946575070977833011265163405592691148943924723786534783006608356712967908062892986998274449944375713101776963201097182130090768558033204530729486814101259163233372715094381568748372179176061468590827101093723691425350159357953625851536329499685168364657167235257125153236915005797310419009521850473906305082582206155726615622286997119558212661662710965020604467934270644377127144138679265790056296930637098353701114607964747878493663554274231282074953877039811803258359012984601297311459335238726516721495724087635711650807677941051650805387576936603465269138010078762754636781029533104865452232266553042032453776344791021071811246878368995722594175850331160573422353074043617205681875795158236723511869115734826692871400908524316642721094194602146792782301948003148765627048272100695510005034906857382034240799586075298165762794247721232265786046112820265798885345461895396828568740037523274300130147282266788762072803519602827530311331525129043401859562369457899497205085453421633435111812643792605882027391318560158203553275727760763885896442782628077489786951629730573834288719685451892611475168630033984274165215141290556020444372805578063765374566031158506396927082590359462808126265741936424410465525023880018453776426279351094919182732658452708198246444597125488006605618530724981455337919654146301291679762581904580550997442362514965575736480504237088399243516576083383262770928070955709976463508613144323935395090740920707970947435124960363553617844873181197730051368679950534146220804795250828804135112253706064102463736807277463361621175855241137)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1050918240397655420450745242683854242715677,39520774150922861769871946921884625628279292384563388442302013797866447490228976383387324199973347018090165511542406686390282029733919,22068044119972070678404813124147233,37971137020589300861722612231444525,1676255429421357812214165857122695000002494925193320514,38051939799303351178763326108473459,126446508269,362234832528289651517136359332399618313,2575974496538767796152552912047382973157620110232191790212283305735527735757142402471848559089117264485373911919212923413920455742764676651465,48615614181659172022633423147729233161625283216920149221185994,149024513021009330184012490262009893361534419689555954118370945655921088320618415211002320464684194256,166441856433333387923356342950027148839805467195011682638289,10147658685951011437508997671494809916652847285044062448073335947954949695109035160235424769864186669121608151,229512944518157373995282991556384086335320714396347926417343838702642989341824285831741540151695841,1458263819816973228455420869877108152100402450573580702917427880152752472752300016266348175310190224824913648706183514324742728994940565565929449725204991]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 249916018283549525775553516199836273157027511406316026620918574737670382497681103406996508865129789891200962211533284333345055692910152222354655177208529344495059263759158409669958317955259516496690160182294651815233049094307748680601495010319126834132741301353811965351521245210571939268579989502639475756433813793716188636360542170138645379941276032625550797671677923713906720300581287380365722395915596785082560739408525540973488349747874990688070782183761744940158776603051207800680191021574986472879591509909839273018028258485466791842284173924694832899341220477813668636058693034485844561002592649892204057184384128502285599454880834799089040768687537841721850101941916482798873545459510991956091159996793912877902877861770009124880933119013943800286392155742238946147474757408866391397358293535198884022567044009256115924649524367918337819747982093037052531377140868447154679273190931091811661358310259633989257669348433681095188280963467421481563276244083800533436408816848311632393787983615879746648590892489571778905222749444404500695900615938628614479036163467238095020901853977924222608116805300796897293060093673834571561231799346109952030711442065423993442272478114390753022335481599393075266033185176763751201427178885595404368247978830288708536846736760803149180193520861729437833027678738475168840280443169804689328117933110293538314463144072756747723381892470385704882381135843289083796999983954263886561276652482812365022745299743257297972575648081511407026390266355013714784740519341881419864213882705786336505815135557076175658509158900810629994910206960559781116572823740753736054968080686315086748084266087791810616372855682109149332435015665943665532359091340638197138047242118391822392771011866879515820639966920371625739684574867579735517953565455372092656144304665146939657089071302567564127688990942423125455766660284526551550292492136229952185633935622507215058345070967878453930476311989525259185047809681916576905132636253926323332188330235932331123613714550106280822502414349113977627904118705971709291794771680876547961696803045518910303986584790840803680454189997066623632435856576513192652559737080768836173430768110063724573246733798056269292644147970731132714066081403178685826712525390478530423372314593548220731854534055245730644295311505893564151070157482984389272917687524573961072589388866893387972811856313996875229314777558128107629329607819564736862720117295034619579946016997178632207776782937427170450670480913499713310033463154559835937283240841468640402907873219144303118613209059722854467756537689596714566336478860299739305179441449087651830304212742853683099622295175566453322179845062622822512381351229080443297105882930530533532110885056201975254357816949894829062912823680601401001858214572924857212641777556370562907337710915045989)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [128285187791122649653792630745916775018,8507037007568299095548762731,2221526136619016140598567471888444362070636,1017796322570415821774185911929627829851608266529938030,546977864449176167177729589072992888,578199712603116866558250497722915453,174754417553949115548774891845488757754642878511457828739711,4736724327786591513478630894235364530816,271180037251692689122488069898568997505,362234426592839871549865009257445628546,69821924937818774823529090603380472608389250832342011452942740280713367738530066389245187723016390032274668634430674934403,8615837084598515163938790020,37212286064288032692953817357993514710964871,70507835061685609888538121980298395049262920112932362885366286686615317708582394405226812426458480765215721444731043027593,70971833086654351275741919956517686245431539122581363985328045789743715328163545557386826825876005531801860295944896092812,559878120757253355600389289494289041,4453598765664889211439053914544022592157,8634002338938440380305380558363511338024860813920834996443730846490685363166686132193095448864101789104122580833508011,302755973175349523729278229439406432056221211311,20455298229372917629167182418632663336619655936941857456,570896480361783624690214555511233203,2497266305552110165917420500536797512431738663574207,297767842768886324823196555219233151680,29856974733472189069246165207653057,244591987919657471765626490882205588166,249909548939914123517252182679704214215,71879655309419555348142517423929808099827594192120137308744827121538040171985354156598735693890077722735302122394915805936,546263251111705454308454411314901759949882797942584761404561186101390650497976718347667854975846765106233718014261274957945586,32454083909395933011165300513807146,34401264523347548613618440947866413,334986226591504511008185324701949401912,12163225639456806666106807687321028589210034975736367389505,2579198217903943497289010876413714335751172319910722,1341088528850454624852004050854095286496013145727277892,69909257002873047104041111493522,32453915531416259787036347383126969,20742921019866280816630966259097178020934068925017916692434860614783615622310993658327057529523491903398794714580150869138368,11196286375336947703620743047585561302916438980,2472139788317070366095694158266961459641081875504069,249909548939921379580945111863378222022,1392033865684947537511050752232944039744635590738018313835228502607681969185128394871712828283941278918319431618666938634173686062039,38803229741923663077021279540611655004494846,1392033865685068596482654197307294450051176725958050201749378886685033772422681116835837141518861503319969544191499738133302672989183]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3166622045044374570586641957360256393913771519666681089446357441466904525087552913767979914580217511046420370200573486784836705009991948057393531982327967482847866066168862006308583465606097923574357947873930870384359115850875279872357890436395276399191501601912758265422591992200426332787898673973229091680515944126107617504969818972154583783093249162058675165246665431930732485313116749723631475388975751674305446555353370246904885351493062400597314804345209301437630403588376005567853324163289623842139158896317090413064884101481093447194346414165609587767710088602987328842576130725595477447094715530187623641033226159992781914119257923864137186864262800420153203097296193869987238105972329991789001443956905343536237413824408669312815422784423287280015692052282238791922153525890549898849009920640912059266387675120999969493239148138559998149149577133262406027790217231974246836049787123863506133671681278465520142375220852812455400233623632798587467266695678593934116126580525925437136940848662008913663198974362117286552928678807950941333968292023850557244073794483333588255902471677632456065249285187071543129067027820940947987592399279846349077388776389317495898543654377530086272031080776379305353108415814712030034914079636819005236784151306296535772704129533130826027371068014384829164108768097654221580056891120741304715837609167501775336961824225800534416305914291836242833602267625147539136148554109746346290275286868752692818657933432685332119876482212292286224515363861329626122871876864626112175331043195115875134813595098887654468099255481562160454373061009146982505446521364987217980545742248004586586886903482230020822869021313264445747342237710034450746176874401482225749362136421654088257294501298296356710103581193634951975220218502688190525494193978784214306317322044411847801730565974565266946277744212099460673700765550515052368657050912250334308562846224796219026770673281399155752838039534651268348829451584041077398534679577259786718816285031070982183455867366608385626871924204839893774234730485241336745630494740238122291304739408679061486786507592359285983787541887694998406709779659631494881181108113624744491994893452391849232707854181995405693078596115912850477633723948372989582715065924987717662314801552754766263811875771185079300258033580581415013901155574326748123197481144716244412745222762108603410589279204597737838199789921951777092192174540404725155160035707397099375181900365442456161939004543386194082587529908991381554233551429228626452169355151454205871472590866971904628651419880198952547494219275596576751895528787381801814895394893937196882294629571976024039690943806551490974087366726931937861016516826263941411615601407763948899987535858762473464848383788380902307202905052395090462202882630895601929457816949102543951802451832695086087120501025166796791264745644197323872836583687906768450806990824642499354570390559555905602446039157285316971016147831920)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [29856974740725743986936139547646981,307408744990638924299942382990173752111658987209715706414948819429842482969675214840349256530936483505539856019154489668679915335829265615,1392042666323211365496948956027807746785986881193460600691236497283621869996466813211141038198433148226127933183978408085189707275472,29856974723800339790471362243763410,3367343201196612512266693287131,34401264523347696187571032771796188,11403541427692081891951335252956422743102068410864521582228845573528024928712788151723567207873877928658375242778073115103611143992745297,1631358829650352800327723979126577397204865651989126534,175143345950849560914945186996499258883820085257045499083847563722062493180969905722722379161877779338065211680180879481229723073270688371003711659519]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 945074431425528990070359609018806391139812160696268891056814865883488302234465940401430014384691436137906031872799290600899341994643450795906538651102022740846591251437603168453480931406500656953617712608209879240399938427691199330519560644769348037904062823313375665864107121154335274424233931900967640874271582631144189990602390397374271700702791801462687162998217892635103039562626883358223162208542941537667467044598109033540155217479019435164154566915154671897634787165483178929903510011207570675760661324608907272968255150827323876606839035560016272214649677407115736283792789179421157819218516392566352962919151429776706227841063514113180893126898336452800935961137683007368429694387160791294380445479382370984267909968959400161249916389277660797672107168599580359722452790063674784773277661902896303784254014264910260346490094267037854169410562025882723439888034158816772373820024550158334277075310758092442868580863988829966203508768644442000139094684292642201603470614286718578781764121715553286153701773158731622584441140022713866525452734999931361514997582617250981847122167841529416211774311232880946123151637033788964710313285340507101818164838572573376496137255017936431695299093838976132724726259134460263372065114151773081150403661861245041349079795337535022195939752220552151651073547810988083821219581667294292399022103738917932354085539885984731175311998668780908054967852916722862326324871724273496559010887315721660804321560374343895405512340462468904694063355656263284062912327270823151534799865071865558620688168090722186163232541447932494462980576941261494759837650622856192946198754285906345306470102296229229518810699955992104172995423744902475986910980868661903030888986445840150885300371432373927500737579087661934286899276668526413408550178999138067114910203006609352839005250703723142716637869343635173920599216529241564188712647541270168438085586620973301018609807618100390600795034627681389392499736593588437964616630997500516404452843255001130901304783979715252175370200510731307475440973768809966227093792112210625090607572953966244144315590642619410503695561757277014921579497499107329450191196166925225836826307354745170488998480072099651300216417530731417934092150611273656565034152136975682218923161411455138126920809677028052713155793171371556976205867365183613883669600858143529781478528953806744519315536939212951027065088776183625637699856809507439753926226376817879999773348081621150805155233355636595850920072837696936975418377499792452632608769202817989427454996344783223556954482590269136822339001940070421670832232215242709237306245641877258880888353129340606747560892995229071380999400971013939491595444869757378996745780458264901687674946694458861261077076725929080430917366160295925865427913950)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2521466896135075062695689343867439253848588708322893,19982861653316751837740394833855771915991883476,39144720667606658932097645354734579563043891229469628501370482110108642318677770280382070507401995732059988526165936294961616120815324,249909548939921379580945111863378222813,4534716612285116239404680327108501566255398177152009793599051196265586820034149062501700815794026507187391364613561294058359463688,320673551709033749971743910745985675780455556951815196683226998493260901911816864778282769194711076749067325911660096823070209365550145302,169926008994744571548000523809372122837931344073755029341978733007403589068395347899518775536767379236315025275731089896151031658,181244044937473802393426530774532224252130364923758,169927826979372524615573885185679509293559542799065303334592972807714614535564042153904649887472920800567582335111258712376975270,567164734880621997902429308996132776,362233209648263652449639572422368468905,1392033865684947537511050550391626817219095358224396974403477356822553709754424890412910883230944510996532566665202320457052960432108,3383881440272416934285624608193906766416661927391972218157675800731644,21128821031101851701317225744390169487585257972003676159]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 270054894473563823043365002224003786351888452079650830402104834111774928337529990967838423611447913564868837387170810236987510016191143398880331684265276292253091812524529167851907478673058140809280141554162604755487045925384325880913360747387293521275453612184924493342487590281164541563581705439661145628718606176110732840851531405286484732493287928544141649792119690232351894037657288193087346109653591858598216215383703701333371560410104299982856091607275119803391905852440165482949506408678860518455302548770140497549648721742889245980733944850063994720632651864458786375662216171234923927493231487682150796242658408084341933967867782824774155569435205927269539432829229294870264528809394164977859933782830993967743027309111521082061016037854134286316799405283379221303353090186376330246835851478687584477014636251007662642448234077190581030394739909781803772541466650106040209382876132317783056255985864153563822024393580006050592396836165874083363941600433116906149706580836223919300834599642170047326805894994635320626353291334567290816775470317778487343459522001813505328710919601134081847544114870222899257242683836071434407969852277174359990491203299956236386312573293005123344545876864464277592285737565151260242496563663000557214837980965141131484975196840305832111278965406407089873423669662806488721420937208330900373679955347600934583781309138992094802269375643559884732375074155108875707465793425963371253882402182859056643363966601162625684769961641475475982149124425089386453767198619022025115755189601833863212278739650570606566183282229540705389189186622841246638424779722717778814527990167684746296430669996566445976054711614075034863187227070695386891751868745906523219192931405903585093926684706870238240991231083182721774455528322581715789903243414025726947821658430429341253135119424190745255332511173391873458328529654957996834106829700859576273528531850730706645970487933831581281739182867078741051467400835897194139660268219413604968018579874154187712216309662411210122082011101330178348991417635138561705801590653049950679001121074778675058335260059197390824586140247331043997229786847041452439527689868813073157703164653776728029272405603476492573712843750087396233683591064774303346750723314630206916639404555995885697770572884517718587819892525479527616519090060488140553605045507358345999492107233952531567455958670210700446237871032119193187616382138533608785498198676024408862293141801035856838163737216400934090846667304790807029407811425588967909609467619287395350961144084360548318411906992444467717363696284503699941510307819616434607600222648159935379508939404444500553951276633918906626797873826620769346343432125762205048146312133497064773771279453891254743219307095044500531702893675051316063302221779941623642331901726579665792811593270163846990034245)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20742921019866280706543032691573745463614666024628299480222013304559050290163882367674560718149356721510553394661323423457326,169926008994744569593903002523837928272599313850093113651390991418693470494714669019295842667854386467871610784706025521938538555,2931567749430542671314674819260,2439314162932590058354257566241443509444861,20742921019866280706543032691573794352975542764795470362646741901019257159885660472243596610488652230032798905324152901706013,4580747261503918829846900093837439479300729652036104512904333838889508542069535813437671696960436039792592791373536946712987410721,218001829662727834747757170540064907554,4580747261503918829846900093837439479300729652036104512904333838889508542069562754028326476279801560749457178863443883002161111415,281815159004980933035749098167713636755,175163210583342750307758711591288026681551081129166241970416697655696900150269853466280773596418070659754639346041670366697930078310167784854818759167]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1068193069261101367714766444662955581704038663945290156202822004350049857359898679400302373302172915359501978132197223671914199926506880868863362520567574163909105637586601955239552048606733537567378574643442969060103062351226493072292858251035972526142899139352494557666439219437983035040506488418810535991293060635395167207218022531498469291727622379033885741938387566962320449061785380904736535693277196900388265889906052182801067531261117944259945693085408314070690239097210253863540562897973536179440658450421514107117714660843620279907933062273141934351907947911758934341171677006205393060548520982488664197907932063976866452565641251855037356481742278329751641049097478750211438448245206826363488406682709885307003939149290894195321162391151150005020287442964584395284670111818210448589883736503383189568769623155316092787928104164799599499108470166976018761870421016102114773076509196617434349181053631991366249476048690286821625480186589286086320649061811706936077347576440242562479091989038187473705846685010298544494930495147393639093533331043922172826721971683531431197269445241164303307021419342668009409880203816377440594172343207595857270594096248909797709735855784760794205657036572730337603176488174591150515066148350147868227332008242471422240025556187553854407888142151939842008044159617548451324136819350454059950931441088205594622651822150033558864911324495715239275170687416501018535748583095165726705000022378475251358392036076811241113236561687102952768572270889717313266618530126615207343409362288229576221332223876849664670482181617988801348699047470051089223268821046902785476406417357912235190189194346246587936811682377087869731213880108370420859032469555416834829432559668608353422407569863570679181315378884183754286126292430928056091593069046915882131734161785816854275785322057948079768618433247390846799956854713595512155571383136055090247641916296188695645782888283562912768868722141357529609659572663075059921460921193597173086121569495993600180113158720017838242544592860188482965939946653023018456000187147387741322244810813407189000086970523989672679989285679575617606405140226710364111203176827443852123266777617285766432692283279584550768664169602455623047743860931898989640894923425972784247993206455749281169118165010291936537647750753902667627719477111869294750615740324219359570018700883130638617275181941550982360444591901687083327615242815169496210544764282585765405422127647836069178035555864502863298620436794000387135308589094818947250657474427463949890289107869904280979028047211327855979878315318501991001358692569960574987067725364616995211322042842932955620440597109710779345004222502725898301376934978581972696122842379092702719086065583136552730499686191511153868381528366587508230077626139410432275637311482537483380888296122877092526380219767109809589964130414)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11676239053018351363564412300298852928701664912406719916334774882468094755063191536999541195818391169045069961211369983344269730198430344,575849358916059036645192398852874203894491693375805471931087451308396520892716616501890029548819657014583037148235583107211917,3022379892600531615642642723446415913099108553951575495137832356176894279810253909996756067538680588952184837809671337638597396374158,3072287947094706283115054178760991419760964421308340193490900988627957463350755171211475606848555101357937879606976601931518931214991,24759352733128636790013121725438616597882532299855477013771398455856341433924952692539163196422114316251345350919942919402140231228564112,24577643052054735067375790773466615464294121959683647498701025906061181611896603211707615433743673424861154720518376374918756580821410449,24895634993934063081991119939417617448073840054984349150074177868202711300446214803162824018430944984793988323721117827764677969033929362,25077344675007964804628450891389618581662250395156178665144550417997871122474564283994371781109385876184178954122684372248061619441083027,3039015910765256504800113208551274415319727176403830394588855233660582007657087663734995913975305426420769185075439759069571241321108,294861819739838462502290503202071885714492859029,3061197268318223023676740522024419084947218673006836927190219070305498978119532668719315709224138543045548314763130987644203034583702,71879655309419280076792829040396476106387106898508743886424446089161282456627880735133894045071820874949560467829544821399,581401256661882968144862092904065353210466998187371661544376968411774890317565268944820015807809287547882364863979830324077208,4671454717327538345688273652747531893766625804168761456578756302281892371713379275570679274947478434245816991537012074242814091929,4763388597459166841285968058451451595124133663462336939664927593949867341123618471499894186790656026944631100175567750198473106074,172346271447818438852161905808849584856896089279347740531205747133314508919925348014870961069978058516874563651784078993096739281423354496809850479263,570911811031785120832593610996785826,34401264547526950503678560564978341,1631355905219590851800692045249471660308529923434652326,29856974738309073029397391865193129,20185907669662915527694796229499242832029309122524586668,300704163039681566025368734475645955763544892079,4671454800191533456953719215338844385972651380803656331938519960389823166777262510790585289327354944548937139966491153991389520573,1038482426398829167846078,536106195780293407684178330205135552,362235157135993127840170233060392805057,4199335635830786269336103494338,69691383182590831029883487756995,34400789154372463027592879684166340,2693853041988778158984962548421,249909548939921379581107241449963561670,29856974733472189069246165207655111,3307912407904249240252308234952,29856974740725743986883362721014473,35536663515717579442617106156462794,40891873363220322565869724802785995,362233209648263652449639572424784388812,26937060402371836786784952251720397,3735443802899895044956975067483499771355669805160090991212077330854906504267178702,1110756755368968975834735215052132865942231,2472506591164674526294786343505337443062614201574106,2521099870269093985963986493117301184025440511173339,126764632968600560348,69017936546041208619382311559901,26773998929514030035090420015407841,4199373110760162767775937897187,165362955627686351546885398185974834555404902529160303452906,64551319513739737136914518614764,570245937177465708794812574802558861885197277779670739299130098306015217413056904987735478596396348911324263812193379579699956,2627259828078297620558809510227600026479263495608506461923097670715910242050158862283318335514244089077320791549472535720435416316404159324918,4912451969686253803995791794937,8533844848983805534306935547,38268557044842986104471024212521717754760776867621797364518194002992998966490929836811583701469126449909875433282245638651674336797438,4823762178032802832933315371299008337645495798309212095397076309303344322068646666949243627656674585660025283668358948899835192065,583287600298283480776603022431868739055854349614942822933876612649607285392474896109673419522807253474873117196289692955419399,71879655310622155934434143401185965257921034083700697753945193665332092355095565940521484879971208091095702746391206011660,40891873363220322565889516012086029,71879655309419280076792829040396476106387106898508743886431028910908647226531466348447695609421087391075136862688320267026,40242836246231619959664582663250707,281815889647099267244372945255337665300,4823762012748654050936061688621854058356246088943822118445024069494236449216479757796473082937476752096468872648517675075460244251,93546855033423903343151994606576244304616416715548,4717485366667383899165817259616591017999598460662135245479296800743785078901320146926733501335781771776659859804820963616316564260,4823762260674915400262791221853615003022691979732301511540854283488221421223137570608899165430094954179768880075618996155664409382,588838146411231290790068420692089213079726052216629238874760049639366724626443809682426524487184728877012462911626091050410792,4762839094513625028295218681354958669361432517862327403145218393473571595299409167488072879772034181688740779397665923620594098985,2464382518668588766438062217658875097317478576005930,313496019316770187182769683356824076426680328054564233780237630768692025197865141568097963162213798743174140705100914239347520361549898541,35988366817918643343738195794128405411242805,581550966646875081539933227021731549114855856070569325095503156987912364788666178468448111911595575533861328742106362774922039,2177945404314358443975103527089487587222331,71193745187807467917389467157217152536163828970744741040260477075827849185743772141449329915677908630896917345294251828028,39017179217502974132665604968535724516282813035231535729918848925417567467208947676969519252944577239990860019690637400462059154547524,69691375927707477293315879183177,20743082436344684942875495531297289961880203644984626525349432961564586730030520740544084527208471582211835793282770413921101,71887843542439751766905850364565604483777183333050540284662996217659428124000187246319028453284129136973311025675143062350,2651904930412670514137088291321650238099648903480355820660167625590683759828578305294667223855378153905661627999104647232800215106829741564752,4823762508560804469892802495747335654842256234171829079400161115597920167584284661262293453607508179728917887166843816295748707157,543245603960778795673407762657813335,11419370053895838861995490939502920824040465243,4823762012748644199532250182955787281029548850724962052721705290266127747971723964129419548209454105102857095880360166331110237023,93546855033423901963948141558262691513805565305703,71879655309419280076792829040396476106387106898508743886424446089161237559297581929796246827873759830735196637581824598895,4823762508560814322499067776915027633905238591975126996113583923077549192119281033431922918823761062825411193551931464983364346738,36672844929718195734998007997899635,24309140885626566414948165253199162035877815156,281815159173340778526134768151724008309,30506011840789780536677429768102774,4823762012667948890842034334325575155270017360083399698269591717252873071468917404063221158958061944204672709251079574388903879546,319628721057752323704004598670807216216017865570447080096396503807638576645605351826354884650794185791840128210618329653725286206590264187,1631361387635002802742304345586505555779840617553240956,2651891302186575076181086882378667244469597452216765189792851385632073753104723349788718315828488714643316480645049143374930118730412850258820,21724295036169118340625904652098672590083062496950021684455691080802233374872022678054453557953450149382837237252781714863729386097218719186002875,302755962266375280994759994330042058107959485372,8207183557138646914501288893,20743052159593403728032548463844954116391342570243101776214972694685344113219198192709113298502229702101481072206824857510846,2472506591164683164654126553410762443638145026204607,575782280912390102730122883081182159334371703205270368954032896341318213408012976092943574739008876960527379371577328831407040,3010979238090566973903397581733790868415425,2967423095124686850580085631982524537349058,8262797686615782008771683267,2472506591164685823110118123242508251261061679915972,588838136294762742499188228082284488473343092097218060229657851367031161955288853857314537877407336339394354684835420801442757,36961719938346092132856656796184868739457990,13731884477819763197658446701549087215841624126560560849863,24309168112203766376270893918418161478978872264,4542515388687220939129261473781052974025,304842078313136857976633837050013912269680911306,36957510937410651438558044514757524412539851,80553703991697422128367353965500521416641949215252187879416780,294727884553029732389346680702535559521864098785,588838136294762742389086855499328433907826042275721808555554146315370917410533381344298376601283192202806167229780017910227946,298652815707971122062256967118521671146916652011,53792870736852109485689037699475741700941069415845250594883202551171088643700721205587440401240639352308927713631010071490021179157990255472074019026047791624321205920703487]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1310848021196545833140078369744809119369291585778221589907418571168126442784247927619814822176779000028815973918835395304604922562761388340931165735228993492631737953946714815282091704603484403534597338066366134400566672829011020882976206801133724639153307692695292732212918632196049100559494683671408516204057949566728073669993395337003538308994225713550999776505351427845190588784089422756927083578098811502903438388637916374944237031848059949958552358241461886169017714901625596799861184477985870371812012945557475380489764569941385932564884827405395062357696263255213992198303042351856069127428389810490908120595788006646754798896853276276078783604332768880675638141270822597857934073145886068218031691722087932180883510891172520145934219429594833693166093139768637869945146365116762505208614951499985460000298726338901633309384257814485629631854187080106104441261237343617185774456565693594471716693844244546007381035264114713238102266484919503600933008705601638511356401511642421747766847708494351826438069218714138292492400837339076599086995230392216767532177721593920162276031270139334998771363761866662042272390293433511562260661889325564763518790391414344073912776813424257656647276294173486796154058209591579203051956336831562551697737279577300311431127125247707826193601353466601053696414505137846771498139985135755281875434338182051073491980284905759795793718643485369165829987407480101094624063391028109417538855819804984031283181434101613443804843356030136537522444975867299705117308768068832299544630430799988587529828174466516438462043877324356274790700002762834323473175888040491361674685865552072454421201134743239622900895819676858382895020595754683739747408478604332670887806486676962966878491777451939301054933203306840843704295608945412865806664835081704761449838833714587323770673343859412828195888779550078932644602118246466494233835519398128840961576506114158113539805975809056920523797000569156948568311233006421538965317330353956518900332556101210985503327966649655193754548586393295577467852061821473423404227369734356423405836846283694584097192552503633884197713565683935042798016053054730167278693931467637522266524185933505840524994946317159985808398561848797455689473556394260819706755240544168992909766929016786877001303835389352506356022922790104861196557757589574636285746482858441712901721505569060013052845418409156400937924207059327496855650978444098338393417624945634177030500999330903606172371401529681633279750928005095314005337233425170195484765012775040336141316849773934454363357595816624963315213373036681093532775384797794069776401072631237356909547461404480173607550027440174382173694927333569943378576727724339237667525264502153706755714051507551835322228296140453728358458620076119127266637992026979751082685807373239684535900682238708688811812903899374885741988657015284333674133247337790800868290249584719328762172093731801681416166276366769748657011973925407975399230329465195643160695736666760408726394589276903318322285305149294943703502485692508314500486073867341844260350999717762043475544821985523178855489784865046247136601135653843685645440543919373413245287701772910054650911239391460451628211425394879380053263443863719074166891729709458230932483524071163821092925200431467705)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4823762012748636808198685065358221976333486357717900328859220949729436160705817505195623759764502693202035080469300160634867000379,23238612482852622938003934053403255117115991117,2967432401262328458466435182585465026749519,766340221161711717358096360513819562048757419738637402,29856974740725743986936139279148132,4823762012526696385651399520247217621102781888205485099905601242939248439594210533767225885265298385218446228067057992533859738726,297767842768954025997260547760104416359,40242836246231619887554211526124649,40891863462119040783928672781083755,297767842154857184562405401256725062764,196734181878692968323995854476166866034,2651902749924228386611948127631752528977779203944184807542741471522747699868188549645630192696510216418489272271411084816908240729455185732870,71879655309419280076792829040396476106387106898508743886440901938252574462784396163543039712450983806268938341868411921675,21724294663936753469139739940755759604936093546878448185992447080924211438551335166702061930904560324918847064660208993036794685833425752713962774,4824302178147511749392262185359794203035108594391213001479944174720655201615922703088421431317999093368251054183794969846952863011,71887647763721463431837264353085106895196089343096040159474864849576575778070135119553802988648675177548720767742316225831,588838348149503016329801987560774525815028734224894303657793036730399988500065980639504856405526656071004939839393935409653064,323717305336751355469117380207035735882929234954329226141114294519362440020434032775174812318446591968596748636839743915130117038922638711,39516440500600541918125943682793066716572901698126729110688847072617904465459386535012760816625442306405937863898083908966262788695437,323717199973947152854150128264458743914895024802275910110355857285702513240217702442650908900767327245467791496665414654008439757818930597,1458056990842904340217050071299289048324505485886892400100824957273616870509124375075058768968113813587087521763999162477850925026388031196310218616186293,323717199973947152854150127663121750307088769501284704244465743675310089892316730215452315255099638688877444569460869437554488940748187085,4823762012587246190818179873109999512671274068794233915768577137848306948382281970337229241547115708107128257742036660295682860509,421298184194587921014621391583066763500021925820680223272388240866,323717199973947318350167198733740340121736939899958200892073937141525923390710628747834615203757067482383168971777781342836802861878322678,4823762012526696388507337393317903775177674466989138756177924999090441411166216326549220128817264164064443104776726130853190673919]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 25650836917656013053056581349696795235596350337206412293592246737314147795738730189430093519027734391177298077642315148479695359870886073764003423487300369020825505590150559976221888214633949613136830498494975879963129233281192355324062075360902288791316070997203246214013668208251850924559056410424239985988876291158105014118993296469815946459107605133889038720780105519222302261406969109554016794393919325767226132590376662501169430548821012637504098592704066417543421105280935497276796998185997603228033642010239780475997680754867706274962021715082216904149066665788220056471653961653910699678857675450872410571440128228197961217635163778508018378670282739670129712018720299389564480053183964238048119222847984437451555843052781285009177362200324837413268035243408904263388784837645521988896970134221590597292599083022798417189385140780007465919188665847555226150254921557113069367324715910037077497329315106384065974675494904325014584168952752683516500247871814189523755169593949719669980822800611818529144603226849861981891618850059718607210253107771921203161570016847257412068754856660515047153648466561204376582917115268465630798249146134011263244988531266537996289008485614002287240473518085622408353035225305433228689227962624430088292009660554539336281379492963580192820358089636137778682701025691716204946642347246112657410058031319977055758423443288651512647379912209535683750055242048750177005803312134731430053932366739503133892221895979936903243650288311259219299631129687330178945358195430807840106460857064612439623566513983844601878926220664778865703949571280767336595313381344634483829843362483418231597709722110146646117357662483049761334368469444117710864635414541857054352077167044620031031520398201382714705179423665820231259855374842221255464902052527129843864415141788776093626510611391910833517567582559135683480170870038652461983910692999288374794803765673183677317035567227877556012075978396850238478396511065281477058691057560352336660149815996782536831353325015630480105690284494880500236233366475685808732913004181250856565917226079992933291033756863306751372818744035868067572598915000985384624645229750966808833613222044633775461247924594077790815460208839658982888326669415582593433715156301089528722231435354491589618209470565658888407212222085851225450466969077635045767942550489115799888829850473777141206239249636297830727899632095078071850959900984128977574526497311032445686747483156311013147990836245464268135269793083830545407517543904143012780038392047392192154036449910445326934751315818906892049932485522306798646933954511942123474526489336639997579601561650402630242083958257083830890586458476840476552098810168311807820686564112006857856798793451937633118804975434956518372833329740400013898201015935023437245224047345684105171891272558699259443118024750133212236981078985299353474763026658215511698898062648)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [61953526470346557624762171866404014497086902392284214063353428917496489549,36429624334420296099530252088911698,71879655312576143363301972646790013114449762490477265634636915797760558443410363849416839104933005657751830307313775912832,4922330098868543763284356245377,4823782918663823628787210215117334522533634888178702086808396682970290373394946066813243713939926827376958441104147629613244327836,39516424254654316945803649339706012551865314254599787575028272877746503384891955860953231181058659473744543648684208557970496839329703,39516259762444720807391523495970792605898746937243876681935493257196707056599438556760577107522264824916385697714395312730230801672132,4823762012526702545672399454362956244682907379059524547063041877600414191321904123331496528548187951185187825190027374153093457912,2652199436400453752410749747659914165999940813443153753716428294076550168948813186985240484875719408489998817102951182436568649716899975899135]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 488199216104375337774998977563576011886593429440445025638538080447477986401925855085590844002274747006338060880365469057029197298782141003383902464395966442304985479850828601915127170961238707077467595179130413782242657935625785479297174412973818756581006247066403794577615551817744531627877896612244659758005712243007547468639051623231651193823617324693119571433303803480861023219078638879327907920543968756882975167861722857366752355969547008594881574453735504290283445730717094269747428762093525164658070532617873605981095765411819677224169235113585219662623459077243088902700635646438933016134875100791024524170052251441579415084382935821033378505731085475736432609154595690483327938816143239228093431986363049496547222526298307398928424218466354969716560429677053656762022891290964324630617943060222698910470231070718727656489041717590602701886129736311910706418862919317976546736253360492085308644036831843825853866874979665607190268286632101433130673307682197479067925115686536327418369712348956520551636572271465065485644575540375912258600198764277905900477679173897799151847591370855533272543046629752292007619718295616703200908093867740836887765870400152779953450893660470202211070540602926034305433638248054139930538225497549219872441556745821979601363806656388491296915681532155647338387050332310862883674527387716778753353925502830781969411645268139923432684588099934881375318102667417016850754821071684299178607765440893607260360982442219284830108048155363246745858940104524480369921433880733166970049143098006063388234107300769919593370954141564096183319883768872848335825798105551199775103425571542366496942832114278522310502902052243058305197551388202680195951094862544029876413797002357114844760209876232416361697860014689327975469387119278092830530109043864851344927118089086145252876609667317351579340484191987887464054854118904470339459404767508261368273347470691891949490778388889606757852657456489081521928644301424124605015121375950909034011475647784677159639513152607054699880658720439603156511390262337892931468500579129368630661327907773870740270419041716276925747353396149085931160770811671174255988068446581769519926044357444078014508341831627035192817303974035869980574250391669983188531605276638648988621158680627775452928606093174486747016593975583430679948887987081181456842324495364131435849399173013430542009764828386607806636466902715980891479617269362287302148241511249993254738190432042282133144108857004501556864630379179434524774942017200161977750682002790677098767999315789467560361972993352975766385079445607463933701392711815592249317825460107399121627134319752712991018550558420717554679267609171541446383787537004709791584053994660305577161010599429031080718291157724383881866793649698206509739944648121279374140169189780576334989831711658392)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8774371986013095712499124638720272962205457385071868150198296641743310746977644944996258772397129301074496193048979740,306308804757870416542864289748878504273898337915914269559644648017509844714987748729629791702686596503061713340123085228967406395090643232,306399171608541202140772594825159462679812039730813620152860822388086984078778033880197244052522535107780440147705039954528271039155251494,4671454717539370922333728940781572181818647042201232611372321869597608082059966508173123852204927959865792001232886166759751657776,570245937173771770713900592376407701875808813985444513742523962680895064906408868571657615101576261449928802970867758205610298,4671454965465642123064269934882864555446227540777331118617671201038897174189991572945717582100869069060097824476961567358215891267,244591987919657472651088220817162938692,69610099752657686854724193405323205795386818113457582243960444663170672425810896966052678561018099798908864595191226542407,69610099754912287734187073304097107168304581659738237490912431739049671758481817630162702666743250837358242550101884119368,45615393941375956292103834778434322550106326833459274215658414870187311143354310341164563042916361594959161618107518593116490,163707095806919658788790017937275737327956582181198,329669314529127011824483075406943398223,570245937198398024586647141884082101938398572613619350786564894822542824511162282666647710993296698541687417139898124939143509,313497427839067836123662567569646448677547132959785078786242543725469702392528978273150976499060783794856588768512871289927717759012153702,38803199170247925010986973952662101699307885,184169367571315322725134444112179844047429137705328,40891873370475058345429379814435186,4762839094584244505213400324050641162700918039192412974594562292309410297537337445011844114778173007079878734608515377843346188712,2618693352328898593844667478584319778750369459512582658994840425752273131249879553162931453270907960461805365066388513437017697305152490416560,306273059493404597877296003619578929484580030116547073021676304442538358485416541096802229201826345980456485818086679816283032695597017538,22068222383337875347116988274518467,297767842154857184562405385863562275268,11419244798079120831318392230103680640201271749,297767842154857184857697454617018771910,588838166586293383821141506573927612673668454557165711858014438900161141061333440066310476332257050134409859905190416001116615,93547479535968531620731754838656181510778814212557,30506011840789780194377462024153550,36348613544293942338454814940211663,2439312173633945272344174482106995913533905,69691372300930018442830211557842,169927744347357952686691144728268988421672984485189203631701250227070361805591701169535177739170782730269855167431276497079478739,8589247504806682855256205780,587020242497058107142950653594999092720197939338477465521686825532361382740851952958776724712465056127047776219835621399701973,170604913767240972556177666009868463808640864132555754771453130861481164662061575825027216146566149914881220127401912209311377878,69691377136633296910143003404759,69691375925493147428529279969752,173989520256838650279092754944743091661872079485989116444876058607108385676186760831349714921330597784372771786937975688333994457,38313243082525767351176026633343068502338010,20742921001394034849115767551465440801757157659149532343446367583811826953454421958419451200288032523359022999254824124525019,171958839053606102250780100489586961646669760150762619133468624220541950988669518819116100206994775060141817053906075987772287452,8491930490622983636436183641012005194974117522712338255263297013768593427342243241186620915576672695254951243282475346192562702701195812938847463901,1408686809526929336129429648057658456403965631497447120923094240859560252758105600049153927454270158797665280717528280069605892925918,1425322150026654219185108923376324820398152455127773427286959824520027805213156720252457156668640038853014874920545830290507822115295,38313243082525767351178093281168873294506464,20991069220407744290373171091938889867126429550311671509192781694423184170796451523294718738949595913796554923496146693368289,570911791224741243513593725497485795,20743001725025472232997784163317069722745759683542405599941395586523884265571249551389728197645814902875031116407610886171110,1785870989814090243561679597899646721173991,32453598578868994207128212440459753,169927331187377458781316799781201467939773091732262348239742795492243128853274015548959844601406805742618682135645606743619250672,1392044697086996142336847873992254820262932133299942946100794997592675791668284854805240507420008288788390118483903324189746104740346,93418538258732420284587989872081953329730294611311971044138622731089934357853969856874437319153828656445662556597549661452142395357061556735]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 30512538206758256001119566686557102635690213651676972104371451945460069102075213092144079138357964839902707669560267785952751161895656545525845696171732934767027488717470739380117101350572463961814206521255140345533316875466140000075431270977465747085239414203563694249293858475732254413108720091929881717519758720571675988214343010274960261961046097000545611024466472898307571100901990074470529478545339991826264491106920568624985676637401586493953612574674630912360242444404379666684517166063813493014580685000516508948710696853933825029470181316472952925689354841090792811355488042557224649888029266740312363300634462283337223277770492905360134968771046912505226762975427927694092146294072565212777278375110628571000091470429208851727680212860444563836094801434236611848007500885726852206257359622491352695054379822774169483112375780691590370105098462174476154257551276551744913384192862688523942584306854841439817083942507936297637049627400809546151025222390062477282802925891321356679191037892106313738505679438696121200289858732617375247998067449655778993478191511922100498808941208496453419587634566994308701694326836386293800929273004466805311138321434349607403087653795863374942535462855911856431339863031481420054736296578938126081435889400765420302914662987806550923808503249109311201219118280637785775969045021580864136967346984184053372545143449485209305671799083579564603512735684491621915745339203879370112645582898338282702402014691319927680833223712850825887926929553948403959975108599323376598950775676588239137775717588225008825751091481282782195428885404163783455852565597536596913133719042721712504998016334239657807784698041430142957875808355279406627986149490903100333547712250930874294262558618011568017057279858647440932254848471192909796487182070728744900083729935268716012097674555821930862926261700839736852619148735447331884309928444873115062623212429702757643624650654665148097316334344206433131576774923650595870763207019339268986958655433621243914013068241665874229372760427948321524588163448112156229801093406452732003591295491614324516002693475221993681697483049087866342116485853682275616980823294877766121344739240387578703459991742501707486014843288267352162181257282337366032812390812019846793274158220866633214169051273903896524906280212094433341072546011650108978483758621578671309782962197954474067863101201266207173139342496349546524662055080312778154372703409223428497829634086180481371986964501115616942003924910813113996215511841102437118340676350938672968270514745627891793550682600181103720828680563854895650741304844560286015183687184901585846814994419698872054208780376001931659466400070870944477190674155443223096334880508223698346445485258676994271019454213828650344647038980431593631558466839179910186791004914125094512029316715166161895956699393899835315285473100665053773473759999185821730342362216903656133865551593089196774011411531206996290741302123482288742708266710191934627310507638645760450534913)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [36348613544293647046386061483715411,309096014802666939033436937790977877629799134833342301571506678541916535641520244020701953285311033368371258405792596,281815159173340778526170805745641302871,336186096516490523694491457273892168261349471931252337215494932390312893850445434995572314749431585873001767499836248,365737601163786383103700737348999878615159276384101422216456152443497185179068342954133014440595272603606738492566361,405139607360180862315979777449143492420239015654566868884404445847742906950565553565547280695480188244413366482873178,410064858134730172217514657461661444145873983063375049717897982523273622172002704891974063977340802699514194981661531,419915359683828792020584417486697347597143917880991411384885055874335052614877007544827630541062031609715851979238237,434691112007476721725189057524251202774048820107415953885365665900927198279188461524107980386643874975018337475603294,454392115105673961331328577574323009676588689742648677219339812603050059164937066829815113514086332795421651470756703,464242616654772581134398337599358913127858624560265038886326885954111489607811369482668680077807561705623308468333408,168994562290495318410990619544547934348001003972329130332956341953140987011683738882774961951228964930537839437610715858533235784478809366974873840482,70294111195807987871727587750594995592589318039038753897837823646044497169786668071508544211806544069133964536723212970851,300827944173411227865325579741685471186694286180,4717485366667392521812149419936359221774724697105704929223085347290477009092130279640479984743652251598239678062816232070006811495,4676909069105394925903251599885962685289,69610099753709833931806870691417693102748441101721888025871371965247538781057326609304023143689836950185240974149533412206,20629851660078368043141657540293355764314375025644968501748425690876593504574988556153858977781167086959064916035738644832299192112175176034134911,575864912933115137677738422002360655776940012418815741150484409582375273736670929106161819282034278462891942442110823484730251,4717485614674344255480582704331229813305887826160154039065286489121967871525671241838602969998338380440150209275714857117218352073,13266041754914793796600785686603647370104338816873772821477,8358188295563679025819427277662506041389302639027576869768092792660965310766205657913195585079907379618476184901364731,765278710107748344317139662605020027796088202195425587928677750151871790370793165488249562590089707261816960712332397919004540112353424146803711]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 42630746895542331605697785524843130205614578645197373049886455261617234196674303771914559845260251091115979632387232503268187420198031723119155176943200274087834187980093037117025759600366979043803073117097007765063000822633043197110607659841807515040276729103841966679686906303334174360010254267173345040806132565508029714003069254384709812610638084451907155510436199225222938541463322355098756211366473466186430766963651330214840209046149147041997372328244591348479480856816167319774374370694884932147628725016229566528134592326109529837955468543574915427050071852885475149776596267411140954493721067131545931329719897683898676398456380838567852486069703226059412105089462023345715989735248557024911967040680353007142672708789364444246338278491487372940594262255955519580232269130446441635521059316610047059628841474866463631670908038205782530511442949978565482373463595627604789325700396808080760898920267339727728913699188920536608530661631930330906684134496399201795963219813104223389989487646740584754673963047647337253294833808126653940185992432482855407522326953823979058230502327900955947648780260735070070973616258531577151450107432866261540319808510172046921178954542547282757155953429442203577233943304242400987742912659592771697876644589154935534204659865485068633815081225726802206257608097163751709687922002847153866739023818230947762392885697740934368597539455278004112524093275045725231697958529131940056328005128184947550664297627540418511423335193494747747302607436647552451647483539548338247872333163732864488151662169028212592332844776762274989438565653443478850092203368706262161411289030820091886125239701789993519662354055202987751538391079796849479844722548259973589033077281940959752448440547693504432474134664765710477009940401360378640388803200213710947690138400658177307223603230355011350951245235383653896861719810013939453443713061468921208779526045635811721136299542892408287525739470570322961862362182183826099481975893775046931678516927259038553123680883213800989326685933749022832054051242783533819672124163424319806620591867285506841937809999429946065841273278204015182454546563480761211147778445707301792771305833525921659718835370883734739822529885144209157744347661589976213631977995493886445154845830357777121285134308369271198498109209177305188922285369198637982802223886727470589663162301311702163900101833333646332190904786254679734169767526207703888608427899494291953015710032272724617751493358997727282372875231409580245693506225194502290298679831087447687111904842317329446083878806455265084417689043572675276870816278554400511164051801751533922728222604449592295151065202884490236877759359943530876046798862780219863551480543236264012607410107315936255176815244866840179688336175920854959679820394540611550227643712657022471719889618590158290337862684267181349646336148852879619200743757430879941517698747795364671407870048698900723029443548113830939261)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [575864912923264636128639802199290895751904108967545806332868034751351741815961161423534056170376672037283788463270259698281473,4717485366536225698895098000005405086571648924134683535939131583160472625963419102359828316140945248966407959576591154988061928452,4762839094574145275042710265070103373500145649150948651371536030869446566454255401861412764928867056038900941994407929313616833541,11403541417535369758563334682658613142312887343696141063104238363383290028136464913374968471697751542290034627311917886223170938639330683,370973704793714567072095213003788860902424238281734868893591037627517929265262227324557251260195928496527058259845215151074684292,368942858124720762128735116417034867370970407501695331184602686125362175194916196278457347074512406346186784383055998836365438344,298430914521246618345520159337830722956,69610099752657686854724193405323205795386818113457582243960444663170672425810896966052678561018099798908864595191226543501,21038362841703558601648008716637856687000300458542458406550431865221635320450440822853093253882706242805662236358493884664957424753648416621440405,570245957375920638710840717362115752563985227570996778862713477475327828794314238297045322745815857202765246653956744791829910,1392033864445235566230875815754225237098741130822282814980774905282907059285481413834048760753784545027933105024763457813622005280151,11403541417535369758563334682658613142312887343696140273894999087208483457513297896817722414105491297064594998655855724008791182026059160,1392033864445235566230875815754225237098741130822282814978965212163321243381949766795547608388744206431044214423679536615010691296665,11403541417535369758563334682658613142312887343696141002395833671856938985371294073501106440094342043525358433152758059270905182961118618,169926008843412544705917457977810697888029923196079452425971821123154129396723234115819214579154918586067554100270270736389746075,11403541417535369758563334682658613142312887343696140516728610615424671237403057697277257204159101074482653466811093073314888856599899548,169926008843412544705917457977810697888029923196109097010399373546654066301834098021109371199216668396610324764530969951424589213,1392033864445235566230875815754225237098741130822404305896190223166100736614413477625938434903936945243546350842042590674873577745822,68014217537519886867616993327680448256744617260468855798194499012478004624498632159656912657416547498482246125462583618975,4655885527140485027409076596822269880170903509622515160921142068828823295665693428468918588176220502851556889325905047913828036000,581483888667832250768829702120639209615481452224012131514403924342207722962179575545675927570771858384096467744323522030316961,11403541417535369758563334682658613142312887343696140516728610615424293770172925869924286855810595927436202089697912192879851071198047650,20742921001393132898671564694556969957034902733896417532399870036047878246452173469227739492823173704548014715892009604853155,71666098902067992736518946996642021261185645830371178367177450209453684263300643819300641816368200552975761525002693881252,553554273960583223438389803876432473758069156331916072518477104251174859204517596559308991316017009372771840146530047531003301,368942857983463331235983566672170264941543406251046603784070575408201907705032238655822566935195190202879580500603231578456436134,564709593433918668875967175402055782727131694280438837568610911111662938773790578648717424753400480125416015097069590297030055,2532094848802872668294868737128536371708362150133840030794074156734014564110138305370648646794594741353764064049900924328,1392033864445235566230875815754225237098741130822525722706477459718865866867666468162121140508173810051818020174542159729189586054569,375035149791834262323924418151000282844601983809245419500997898705450831477066084018947510698607606268034981110625846848588459434,374358228550433464057941387984656948659911919921280829463255668050563208516600302301174025441289061196807754895092692391003532716,368942858054103747535327297781252488301637628758437437714875825119675276274792439756174075429366913583336287686183701039775067566,368943106131682346899944400621809835001865605237665989969796176839049911602874708619268717061191150281367980411365613516749909424,373681555315970848857231729549788737815355610005153957749628539403576852314456588346143673321623029443155514219160980949074816436,68034393827317828115628630963651728045988680904459038510978905285469316199403249450065619975130689505597566669407870102965,20742921001395988836544635380711044849613686387556308579760115726676968629503274804258460485383927353904758714328471285378486,68934276542226399966716546234830540687229786228562910817101975260607061365434622442171807596788602616753619582050409491895,568345401262266238697397045510530991231799744826967182729631600198830968754088422641202626242947239913040904955371391264337336,581483898758439775126728362890224635261635050118651610310177891871938234239247845437490765075032440616449199819126050773904825,4763516511789146224080269840854264103116479780888647616134252979353458908467523251879611884027527141095611535696641489170329611706,67572543208079006789779015277787865562369974115732791477319617112382488904238855427933186348697198077410544869176825195963,169926008843412544705917457977810697888029923196109097009515882614398206260442962603200194392226242355311458934038964091752656316,11403541417535369758563334682658613142312887343697136073827473419519389640520901408972879518354332790357256702470620988440021888015642045,3022379894418738195102025922592212337384176680608183812264911628505104416220526269822411804415180865233584655623195588559712362278335,564774613708450772107490074215403917365446802195526457887079858990747306678713659020023983160371156778055395324251849619516865,20742921001393132898671564694556969957034902733898227004757934213090801906214000645846752624216134939182991463666639593123266,169926008843412544705917457977810697888029923196079445188082874178396057559952773735530103874116474331111993452529384187033136579,173989520115593538225667115337071713959923909931108527960976661540513633953021047669325946959099066345591540331189642079804435908,169926008843412544705917457977810697888029923196109097010399373546654066301858043263935400712628517568909548345525012750208708037,169926008843412544705917457977810697888029923196079445188082806771946969229158825074719194875463677488924414043443206302243859910,169926008843412544705917457977810697888029923196079452424315334590181886235164305557384978060800481432410405464148055675038182856,4763516511789146226184986023402153012419437102788494262912858170471420945929168562618798474941127170625541120852818936200947674569,38268557045338848717782463719075195361111189276438823725972329942040004097938356290462623959779692048866973059420646917818123039124938,557272713785028371789132899540363115111717402506310629457302037905818775883227449376389841379999072056375265846622943082294732,4565178071326952421696576713037935548465313535296941099701962066665619790880764023448744688048429524251310748394870542337801563597,169926008843412544705917457977810697888029923196109097009515882616044514335877039089206690739297047801541199886581428208810438094,169926008843412544705917457977810697888029923196109097010399252226894064123907129341503160116509377640485512785906299734675533263,169926008843412544705917457977810697888029923196079437045678482759120462863874087748392622077925678239830847632346848826256109008,37402242627995752214449178396480480426997160433724965597346509312500150934161590537101551580631145339378772124668646682161069785460177,169926008843412544705917457977810697888029923196079445188082820258502723258700124992154709154219917837033447940746636893452611026,5568285393234369653363092178108530756161114727716002742529907993252110092831580312151479207833970706966741901260817018323,11403541417535369758563334682658613142312887343696140820322504405464304098799149894447271319450275332177492135274036925539860447930461652,68034172191032973396683061894051164738161027330925642142841398076318917317218284778255930769883005777947087132125424627157,4671454717377972913620025559356823309713283294521405240911998696458951315153972045374854252615071476305082069175714011207279160790,4671454717458675613643513002558289359327990290697188353772608973058946548778982591863269666791967286183967773397422810453661298137,38268557045421410077164295582458037457752324827336113873416000437376958908637673229570886841818741638478052597035229702348335912955364,1392033864445235566230875815754225237098741130822282837207427732484463138284347496645382044906092656511121320306129148922442752830949,4671455213351531192694281208776585207265791795216858686476978033166697073283438527184169859522197778100032871916278434542448127466,4671454717458675613643513047354824707693552921128429305346408634821649977168071269985097564872751542575787694000514192635603299819,2967419107278430314271948121839390065536492,21038363585986534304897073193021338010079635069907081103475437494923447757040913006901944668413843525652624395169821305554148450277817414165048825,313497422297113219786943666170307074769908881479358441442948215651719381027331168601775256114567910036822043709925479504979882637751594491,13732668761617508386014553664632937260145011717638175436287]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1367657568097519770241537868791536607733020534198676706929255186628879554614798517732717450620884955072665282721268352623575094717678831258659976035213602278812296448035008219644071796257087341858317160619434308465941864184089227779586319742761247489286323630213486673498768695629606113793285932690056301311693738840238241866258931861059308405246839108612061193362620956676693134879848201833926481841302762349226985641663514028453707405902032848456805402755993077679162163906100485727137109995713904795020506939310928149309067571967080418680165748632508345887101010457823445818003512639435148544935692259079849217951581547947861116216273763638546426985307879631476105349481089402771463361504208535700534949887084530193542230381650632554718337109638958229517843122525942749517731406269345764779463502251675743244332719017159938546473598082520433021241916578790246888395430054012665869133602485403254940537993116961510395015644869024805078854672039062503852175223309165680272155762696542441249651724389662695857282908380113710639891271100928365012576616296157238492416858776919518913725806659412490841436654594707046523704912648741031168326330980817081106482664577959565812020033149527745411823518427543419123344603405470082502973874487424865215136143824631216730382072263726899564173743747543454806921938785608986086158185845921060717465235881154319378042704262353171655480057415236200251769204248066902293550047462864501762370065471592684111731583485611484845269595035005877912511297293539243035223258692747296420805639664030042992433219623813213726790757183060600663498437709816928002043551360814572558413190293695444114532753727481927172379767638207383504600788228377748462744600851641307857248163073100935986698096740579642257537317567892114248879692766099782675760311156141174162066020801151882754757258065659651559901472394507702884319126152059935373008041658563926421264217780220480247475076243301163263019346737912659953498429402299073466259398675186869959836767839555549981356345282550075273889848248888511075164547279142209128972722623447964640002522018454008025392507929695069479896877431058369342205401672799070034987959440525880022949656442876141821893579468679642948100163551828932296465437512667729611190117533493570885632589341448880594859908571864389652318057533272032036225061081546556316867263936475991749640627448024574350745230525256497365770880617177090464693442228946114571582737548289873533140193794248631534505202881390463243698171894496733816786754369947753560666826135673199934671652499764848093433894658961079669698408585586217573866098490501125015782312015191142490245946125670453801829200926195730467331017064360860091374929606714410291324111764070743697242458717602068411064786738586058628680883459741751633383020446053697923139964915858812070647806357737897755056592003888132753426733527818314875817199316962360872010848790226752389324895087636946182557812620288397398093967843573803545704869372110219711344212301506886388510658092752505314755131815722135508360163023447536226390329995238033724730587263140616577383808516917827568941841701756429463811371480406995372694233853734)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20742921001394936689467552703858826804045451621854201072124476629829638302210702476721458992298081432778900682198851640208914,202836340245688739515007262084766518080582405713589642172164401223653926755824691019675201319198972326736258867394131077056731049263647272475,21455435135853907204324508917716837977509793683097750065550946900156544767679510363105951444364278630425637021979586976381247620856725009953042026,169927744478516152957410404339454919849622521012640913171424607726634140996029548601128281190149054200186476483768814031851335276,169926008843412544705917457977810697888029923196079445187420239122655075179163787685571054263452320447816819394082009030011760239,4717485366536225698895098000005405086571648924134683533224039555139355168526361901480940283903722912374820238746546946265223114361,543245603960778795673407762657816186,5588459220406923626719779046639804286429315554222481051223897519475083902378586883984523312156471783774834894791854108284,69610099752506958074165556330628203951214513916529934158350624389076675005793282837511255648152776480981862099290607955633,169926008843412544705917457977810697888029923196079445187420239122655075105565088511940600432028371027596056934147603976759127770,570245997723573480329506072948249851860756642196282021388872268022229714163111305369108504573756498982277293163284752423300851,69610099754611674283592022650927253651915546520234150124652166795599138514125694874948032785979897365564992156113796444051,570245937172537000543564237460506246768349298004213220625450961097741029718700396898553289374921558546306082896386137390165921,25022830042929340718097459858744777544776003491,313532147418823388873320695852149893194951072021191713703613773065323880932691135976947828119495712157294380916564267689396514283476594603,69610099752506958074165556330628203951214513916529934158350624389076648065202628058191890857372566181412499884376967983084,2432113135650779117,4718034869552396842762742892678171035848460238529953850028016124139076041479320840030666141569885412249651071701691026596283133940,313496019306613392215621455765510709948642038122579693157938162507074998636662921331065566230715718013383775685716094843761004139088293887]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 64276810316657590013181863107487868384694446404053469455180112880400467341957414600908183813949754820265314209949271688776176208251330971596797527413128808866245568870385370847231888080893376087363915860589434362787694639476909952639629717907908626841873719805221759939451240373924887964949917830508089526489249447341813976979118108195238311929707946625848506937987236584722824307118548637912550862031791975953964203214878186030667638064099173652986197593087573160891029991664595374502213810918422190018248532774052958574218877520029553431867111336490395940113947807960664508057473851791498344316267943662138720192316086139358811452163720192301081218109783154654648784646139488301332329102954520802720682389052617215096254728298111103956900170375203453654167283627906627277096764785568586319631627603071292006413380099676788272889502518888897156758793891906996765922666600940477460665540561198182245819877481790043964165878212096361370192413251163791169013425588447131581810222733748529819363831392533531012305904436091995608057580157140026170474445108394365173222116598681422181567064623085267887974856393848414030544384111649563914908326956518153937585574732474532938237980804897809846143403497404204588892124530219984432614241143551197653662515826297903698652607919929450749933916995287232586439012970512618746245496728614061380417171295339950337178795653001183427405087591349553448678266176493222950489965951761667922627602558971914921625000978899914069984141942376387565973052811012842082651459479483106216291580127168490062792419682930372441522852464725951930761783791238653851336685906637399224693158110234083818165208654109961271665875020958531922939162633688823207375283531604255186369756366121165282744470730355089292699189312126624143737069648191820221390991541411173630946392627056356698144102140428219604905294223679729232547325602495158179837968784816804064505904334167063464742811071963043092320382256902123906348962609084179376051824929288638998576377748218301517418977964498971628344346626146221690386729658919053919668246808388465602522397461490289811065533821348907424663436630066449202507818602591712781497401723742671449472179913279325599026551395435487504994657215757290075011171159672756424257823599223122194086360338968118351942395112593889478428267504362705680792204292636556862855397703835983436937393584917800285981670636766728813580887293786122656828828198193773521277341259925804057404894725905474770898013049375042201460988473688218950891089362551117106440915079955054610085567149819743971553413876518487237019866585172753610368308381764288920233152131669500012721237824989275359895054894293925518086189087297925075566638324944708153102433820569664594205529045056966788461263194786911730193290597473630018773961711879545187376750524227952531348703174394844211922150840308486170684453909248508895279300912029188658140577678254494020405228237145058179520205150864896091977877591737547720376274170785517146914208875312)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37731153500122914735896419541962986762946280093995329561054285341579987359856966944355762444649312370222457532742]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 327 s16 12288 (Replay.Compact.unpack 327 12288 425685640894431888419760721467050435410521012335567718988885805325393503368871669896736409716933131042764579813573164781260333181379532426202390789820875119835213091478674973389847777688986177993676836522895712714926226040411901387578407417701979594573387227124126206615834014527468404470290780185074918862271133613529713337712853275325520155003865608524621706251408051151111482485790866840666901920528952824675641291848583350369994657756656278420594928402331786141060103014451932658126445484201421476192766129000207010609064574106059354518521293338305359850135011000537519989868674262062115374323253531690370751058583849952160310821202657821683918194146977841543987585452975234732616653368966229813016828098922582490891252772430402438665693003917665016834744203937999728645187682031708546011766070421251097672488192917630250254792370739602561663288310936991082260932664718859510580599397005229545191743011656158720769837588222230747889295171313668819224668627157635007807574416953653924249530571591836064871963039432057221352427466703065153750199257227967511654011246034158745871082258062997326140590780325726697487664302209814401705282181542663614855075550370334965130441966941302260456098639629853236126478121377617964107545880563906479032189744411614929401870968615230933042389141404027582610163982635206127709658445177935634991248470934572522160262179991431484652533809558011088547676085278435697345660884307276393050592391685220226980903987375773224261107295209122424085666466252055544704623810588712490195995303033087576147675592980123637803699005467227711434413110900419478410463805454135616320675373132793637123967821886267623467462136383713538786509149656920449581410473927620539097690317672843265667963391503871267303803289454708098338586990409976140519476120500845837864875789608683292388171834789213846188320229121777864573822954396799470205)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203544637039257146136194116183509028400774373307788034632 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12614
  rw [show get s17 12614 = 3618503004345730155203544637039257146136194116183509028400774373307788034632 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203544637039257146136194116183509028400774373307788034632)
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
    (b67 : f 67 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203544637039257146136194116183509028400774373307788034632 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203544637039257146136194116183509028400774373307788034632 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=32 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=97 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b15,b16,b22,b23,b26,b29,b32,b48,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
