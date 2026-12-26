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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4325663) (leaf 121506572230805))) (.fork (.fork (leaf 85214231748627) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 56628540203047)) (.fork (leaf 57842559) (leaf 72022508068867)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 4506053))) (.fork (.fork (leaf 62129454243881) (leaf 118209782161559)) (.fork (leaf 55597677) (leaf 42548682827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53418339) (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 97318524526761) (leaf 136903762043033)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 9328181252))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 931005867666333557036501762136) (leaf 4588023))))) :=
  ⟨⟨⟨(monoC true 4 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 121510599237829) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41233498071043)))) (.fork (.fork (leaf 4473269) (.fork (leaf 52232641437727) (leaf 41206341687))) (.fork (.fork (leaf 139103053717661) (leaf 434381398715)) (.fork (leaf 4292977) (leaf 141304358904001))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421576536091) (.fork (leaf 59930162339885) (leaf 141303956250857))) (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 4391265)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 772530199529286403885239697432) (leaf 138005018599635)) (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 139105066770555))) (.fork (.fork (leaf 124807926014083) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 69825498701911)))) (.fork (.fork (leaf 601) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 673))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54139323) (.fork (leaf 44535523155985) (leaf 140204444672183))) (.fork (.fork (leaf 4506029) (leaf 4538837)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 53598585))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))))) :=
  ⟨⟨⟨(monoC true 8 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424193) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (leaf 132506789224649) (.fork (leaf 69826438094895) (leaf 4243787)))) (.fork (.fork (leaf 4424173) (.fork (leaf 28039358603267) (leaf 141304358510783))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 4260137) (leaf 4358521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384681) (.fork (leaf 65426915254295) (leaf 4489723))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42145980485)))) (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 1178595087991454503742496931932) (leaf 435992208065))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 141304224686273) (leaf 16079800114231795843))))) :=
  ⟨⟨⟨(endC h 19 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 1242968575382764907675556429942)) (.fork (leaf 476933612333) (leaf 15976165094388424707)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))))) :=
  ⟨⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 47832447049751) (leaf 4571585)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 134702591025205) (leaf 4374815)) (.fork (leaf 1020129090227928585098253926428) (leaf 136905372803241))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))) (.fork (.fork (leaf 4424109) (leaf 4440533)) (.fork (leaf 4587973) (leaf 66527500754985)))) (.fork (.fork (leaf 55614063) (.fork (leaf 31339772813353) (leaf 140202833862871))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 4374801)))) (.fork (.fork (leaf 7194383321030331514884) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 453979579121))) (.fork (.fork (leaf 42334217707533) (leaf 4571573)) (.fork (leaf 53205321) (leaf 4358513)))) (.fork (.fork (leaf 822053845287203943693542834188) (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 444985893593) (leaf 100617059377319))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 4473239) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 53795217)) (.fork (leaf 55528894341157) (leaf 136905641205941)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 54430859288579)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(monoC true 30 10 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 6 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064))) (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 50601672770)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 4571549) (leaf 57105189))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403384741935) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 4325729) (leaf 45636067449)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 96214716899371) (leaf 4211071))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 136904298930329))) (.fork (.fork (leaf 4432411) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 137997098901619))))) :=
  ⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360519683) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 110511187435657) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250817)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4538777))) (.fork (.fork (leaf 124801482776611) (leaf 4473335)) (.fork (leaf 58399683) (leaf 96218744217647))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 16079734143533146123) (leaf 132506789388457))) (.fork (leaf 458543538941) (.fork (leaf 136901614297269) (leaf 655)))) (.fork (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 88521223397517) (leaf 56908557))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 18 37 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 55530505150469)) (.fork (leaf 4506001) (leaf 101716973494325))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 59 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 85214231748619) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 458812007165)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 473846227747) (leaf 72022508199939)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 80823433846787) (leaf 69826572574767)) (.fork (leaf 86322065793051) (leaf 56531679))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 80814775779332) (leaf 54532587))) (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 434515632827)) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 141304358772929) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 4424169)) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)))) (.fork (.fork (leaf 124801482793059) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 4325759))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129453998121) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 68725718556749))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 569) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 54430456635395) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 132505178546321)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55253571) (.fork (leaf 134702322458677) (leaf 53332690001951))) (.fork (.fork (leaf 52822711) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 105015105675311)))) (.fork (.fork (leaf 4588031) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 45501833335) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))))) :=
  ⟨⟨⟨(monoC true 14 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58006419) (.fork (leaf 107211175518211) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 53332690018385) (leaf 639)))) (.fork (.fork (leaf 114912455172233) (.fork (leaf 4530727) (leaf 106114751766673))) (.fork (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139))))) :=
  ⟨⟨⟨(monoC true 29 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 46843117578) (leaf 4276521))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 629))) (.fork (.fork (leaf 4424157) (leaf 436126442177)) (.fork (leaf 822024830477183337389646970892) (leaf 141303419347153))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 445254361817)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 53332689952847) (.fork (leaf 4596271) (leaf 56892171)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 1148876064014398190837610709072)) (.fork (leaf 137996964552795) (leaf 4456953))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 802244386511814691661852196868) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 911196409186092209084383756336) (leaf 4424093))) (.fork (.fork (leaf 96218475782191) (leaf 53332287332425)) (.fork (leaf 85218258313243) (leaf 132506789159081))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 54122937)) (.fork (leaf 1143928535577245169356555534414) (leaf 53331750412365)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 455590388467) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163))))) :=
  ⟨⟨⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 136903762026697) (leaf 89620063739907))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 125909315919971)))) (.fork (.fork (leaf 46440415236) (.fork (leaf 54680061) (leaf 132505178595473))) (.fork (.fork (leaf 4301323) (leaf 4407803)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 435857973953))) (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 851768033450220264447797690392)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 812149115899509319876720771140) (leaf 4506089))) (.fork (.fork (leaf 56351433) (leaf 54335955)) (.fork (leaf 4506063) (leaf 62128917192781))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 7 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 15976151900248694787) (leaf 4522391))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 4325689) (leaf 85221614641283)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 136905641074869) (leaf 472369652513))) (.fork (.fork (leaf 38655893521) (leaf 132507191861423)) (.fork (leaf 1109271653573446052925511303232) (leaf 127008828055651))))) :=
  ⟨⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 117110136316053) (leaf 452771472107)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 66526963769417) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 4342113) (leaf 681)) (.fork (leaf 62128917192783) (leaf 124805778268291)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779))) (.fork (.fork (leaf 55777923) (leaf 66524279119913)) (.fork (leaf 138005152948451) (leaf 106113677893785))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 4555265))) (.fork (leaf 99513654485043) (.fork (leaf 136903761928345) (leaf 4440451)))) (.fork (.fork (leaf 4473289) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 4374825) (leaf 137997098901611))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384695) (.fork (leaf 72022508003331) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 42414448713)))) (.fork (.fork (leaf 53401953) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)) (.fork (leaf 16512158879041675419) (leaf 4571545))))) :=
  ⟨⟨⟨(endC h 26 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 4 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 4227345) (leaf 140200551833775))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(monoC true 21 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 121506840682651) (leaf 4456897)))) (.fork (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 437737251523) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 1267728283084220669928156954752) (leaf 89619526868995)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4342033) (leaf 734096635537178628))))) :=
  ⟨⟨⟨(endC h 61 true (by decide)),⟨(incC true 4 8 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 51272843340)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 4334095) (.fork (leaf 822053845287203942044074016780) (leaf 57252663))) (.fork (.fork (leaf 141304224751857) (leaf 16512123694669062235)) (.fork (leaf 56335047) (leaf 124801751228515))))) :=
  ⟨⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54319569) (.fork (leaf 4456911) (leaf 62127843418185))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 96210421866511)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 29140078338053)) (.fork (leaf 139104933028021) (leaf 123708011454621))))) :=
  ⟨⟨⟨(monoC true 9 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 4243797) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 50467438656)) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69825498701903) (.fork (leaf 432904823479) (leaf 911196409186092210184164016176))) (.fork (leaf 4538781) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(incC true 1 2 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 4292961) (leaf 679))) (.fork (.fork (leaf 34638307647519) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 4465183)))) (.fork (.fork (leaf 96210421899279) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53614971) (.fork (leaf 4555249) (leaf 132504104607917))) (.fork (.fork (leaf 68725987057749) (leaf 123709622395033)) (.fork (leaf 4407683) (leaf 4424137)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 72019286777859) (leaf 1158785629216065251710269030484))))) :=
  ⟨⟨⟨(monoC true 5 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53332555735117))) (.fork (.fork (leaf 138004750229731) (leaf 4522393)) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 53331750363153) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 16084238292916330507) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 101717107974297))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43891023967) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852))) (.fork (leaf 57809787) (.fork (leaf 99517816152117) (leaf 39058595863)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 140203773255855) (leaf 88521223397525))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 28 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1148880900271092483464258715728) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 139105067032699) (leaf 124807791796355)))) (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 134702859460661))) (.fork (.fork (leaf 40266702889) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))))) :=
  ⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57072417) (.fork (leaf 131403384938543) (leaf 66526963769429))) (.fork (.fork (leaf 136904835670185) (leaf 88520954912905)) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 76424849481731))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))))) :=
  ⟨⟨⟨(monoC true 24 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 66524279136309) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824)) (.fork (leaf 119311307448473) (leaf 107212249784323)))) (.fork (.fork (leaf 4211019) (.fork (leaf 1218209169838954549289179250796) (leaf 14844950634499))) (.fork (.fork (leaf 46574649350) (leaf 4440571)) (.fork (leaf 121510330671253) (leaf 454113813233))))) :=
  ⟨⟨⟨(monoC true 16 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 767577834835439091427274276902) (leaf 53221707))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 106115691323567) (leaf 136903762043093)))) (.fork (.fork (leaf 16084304263614980227) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 2163392811492445440261135065858036871672676356)) (.fork (leaf 445120127705) (leaf 53331750395921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (.fork (leaf 96211495673871) (leaf 15971647750865510403)) (.fork (leaf 457335431929) (leaf 649)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 123708011454617))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 4243781) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 53025075))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 69823216607263)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 66528440164409) (leaf 53331750412305))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 119311441272983) (leaf 53762445))) (.fork (.fork (leaf 69827109511223) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 99509896421429)))) (.fork (.fork (leaf 4465183) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 137997098901595) (leaf 72020360585219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 437468783299) (leaf 66528305913909)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 4276569))) (.fork (.fork (leaf 141303419248833) (leaf 99517815234611)) (.fork (leaf 119311441666201) (leaf 62129856897071))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 87421711769627))) (.fork (.fork (leaf 56515293) (leaf 4260113)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 7129) (.fork (leaf 1262776220732490710621275799678) (leaf 48933166964745))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(limitC h true),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 657) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4506065) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4325663) (leaf 121506572230805))) (.fork (.fork (leaf 85214231748627) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 56628540203047)) (.fork (leaf 57842559) (leaf 72022508068867)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 141304224768221) (leaf 4506053))) (.fork (.fork (leaf 62129454243881) (leaf 118209782161559)) (.fork (leaf 55597677) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (leaf 53418339) (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 97318524526761) (leaf 136903762043033)) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 9328181252))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 931005867666333557036501762136) (leaf 4588023))))) (.fork (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 121510599237829) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 41233498071043)))) (.fork (.fork (leaf 4473269) (.fork (leaf 52232641437727) (leaf 41206341687))) (.fork (.fork (leaf 139103053717661) (leaf 434381398715)) (.fork (leaf 4292977) (leaf 141304358904001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (.fork (leaf 59930162339885) (leaf 141303956250857))) (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 4391265)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 772530199529286403885239697432) (leaf 138005018599635)) (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 99509627953189) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 139105066770555))) (.fork (.fork (leaf 124807926014083) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 69825498701911)))) (.fork (.fork (leaf 601) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 67627146567755)) (.fork (leaf 460020114175) (leaf 673))))) (.fork (.fork (.fork (leaf 54139323) (.fork (leaf 44535523155985) (leaf 140204444672183))) (.fork (.fork (leaf 4506029) (leaf 4538837)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 42817151055) (leaf 53598585))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424193) (.fork (leaf 136903762026649) (leaf 107213323526147))) (.fork (leaf 132506789224649) (.fork (leaf 69826438094895) (leaf 4243787)))) (.fork (.fork (leaf 4424173) (.fork (leaf 28039358603267) (leaf 141304358510783))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 4260137) (leaf 4358521))))) (.fork (.fork (.fork (leaf 58384681) (.fork (leaf 65426915254295) (leaf 4489723))) (.fork (.fork (leaf 51809779796) (leaf 4588005)) (.fork (leaf 55450203) (leaf 42145980485)))) (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 1178595087991454503742496931932) (leaf 435992208065))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57285435)) (.fork (leaf 141304224686273) (leaf 16079800114231795843)))))) (.fork (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 1242968575382764907675556429942)) (.fork (leaf 476933612333) (leaf 15976165094388424707)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 47832447049751) (leaf 4571585)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 134702591025205) (leaf 4374815)) (.fork (leaf 1020129090227928585098253926428) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))) (.fork (.fork (leaf 4424109) (leaf 4440533)) (.fork (leaf 4587973) (leaf 66527500754985)))) (.fork (.fork (leaf 55614063) (.fork (leaf 31339772813353) (leaf 140202833862871))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 4374801)))) (.fork (.fork (leaf 7194383321030331514884) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 51407077454) (leaf 453979579121))) (.fork (.fork (leaf 42334217707533) (leaf 4571573)) (.fork (leaf 53205321) (leaf 4358513)))) (.fork (.fork (leaf 822053845287203943693542834188) (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 444985893593) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 4473239) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 53795217)) (.fork (leaf 55528894341157) (leaf 136905641205941)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 54430859288579)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064))) (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 50601672770)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 4571549) (leaf 57105189))))) (.fork (.fork (.fork (leaf 131403384741935) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 4325729) (leaf 45636067449)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 96214716899371) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 136904298930329))) (.fork (.fork (leaf 4432411) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 72020360519683) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 110511187435657) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250817)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 4538777))) (.fork (.fork (leaf 124801482776611) (leaf 4473335)) (.fork (leaf 58399683) (leaf 96218744217647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 16079734143533146123) (leaf 132506789388457))) (.fork (leaf 458543538941) (.fork (leaf 136901614297269) (leaf 655)))) (.fork (.fork (leaf 53959077) (.fork (leaf 4211023) (leaf 473577759523))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 88521223397517) (leaf 56908557))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 133605897822307))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 55530505150469)) (.fork (leaf 4506001) (leaf 101716973494325)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 85214231748619) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 458812007165)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 473846227747) (leaf 72022508199939)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 66527500755017) (leaf 52883652708))) (.fork (.fork (leaf 455456154355) (leaf 635)) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 80823433846787) (leaf 69826572574767)) (.fork (leaf 86322065793051) (leaf 56531679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 80814775779332) (leaf 54532587))) (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 434515632827)) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))))) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 141304358772929) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 4424169)) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)))) (.fork (.fork (leaf 124801482793059) (.fork (leaf 54303183) (leaf 4407759))) (.fork (.fork (leaf 53331750395977) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 4325759)))))) (.fork (.fork (.fork (.fork (leaf 62129453998121) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 569) (.fork (leaf 464718308107) (leaf 46732801122309))) (.fork (.fork (leaf 54430456635395) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 132505178546321)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55253571) (.fork (leaf 134702322458677) (leaf 53332690001951))) (.fork (.fork (leaf 52822711) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (leaf 105015105675311)))) (.fork (.fork (leaf 4588031) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 45501833335) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))))) (.fork (.fork (.fork (leaf 58006419) (.fork (leaf 107211175518211) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 53332690018385) (leaf 639)))) (.fork (.fork (leaf 114912455172233) (.fork (leaf 4530727) (leaf 106114751766673))) (.fork (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 46843117578) (leaf 4276521))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 629))) (.fork (.fork (leaf 4424157) (leaf 436126442177)) (.fork (leaf 822024830477183337389646970892) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 445254361817)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 53332689952847) (.fork (leaf 4596271) (leaf 56892171)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 55056939) (leaf 1148876064014398190837610709072)) (.fork (leaf 137996964552795) (leaf 4456953))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 802244386511814691661852196868) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 911196409186092209084383756336) (leaf 4424093))) (.fork (.fork (leaf 96218475782191) (leaf 53332287332425)) (.fork (leaf 85218258313243) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 54122937)) (.fork (leaf 1143928535577245169356555534414) (leaf 53331750412365)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (.fork (leaf 455590388467) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 136903762026697) (leaf 89620063739907))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 125909315919971)))) (.fork (.fork (leaf 46440415236) (.fork (leaf 54680061) (leaf 132505178595473))) (.fork (.fork (leaf 4301323) (leaf 4407803)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 435857973953))) (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 851768033450220264447797690392)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 812149115899509319876720771140) (leaf 4506089))) (.fork (.fork (leaf 56351433) (leaf 54335955)) (.fork (leaf 4506063) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 15976151900248694787) (leaf 4522391))) (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 4325689) (leaf 85221614641283)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 136905641074869) (leaf 472369652513))) (.fork (.fork (leaf 38655893521) (leaf 132507191861423)) (.fork (leaf 1109271653573446052925511303232) (leaf 127008828055651)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 117110136316053) (leaf 452771472107)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 66526963769417) (leaf 141304358969537)) (.fork (leaf 26941189365777) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 4342113) (leaf 681)) (.fork (leaf 62128917192783) (leaf 124805778268291)))) (.fork (.fork (leaf 475322802985) (.fork (leaf 4522493) (leaf 4235779))) (.fork (.fork (leaf 55777923) (leaf 66524279119913)) (.fork (leaf 138005152948451) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 68725987057741) (leaf 4555265))) (.fork (leaf 99513654485043) (.fork (leaf 136903761928345) (leaf 4440451)))) (.fork (.fork (leaf 4473289) (.fork (leaf 102814740209691) (leaf 56711925))) (.fork (.fork (leaf 47245819920) (leaf 133606032564323)) (.fork (leaf 4374825) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 58384695) (.fork (leaf 72022508003331) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 42414448713)))) (.fork (.fork (leaf 53401953) (.fork (leaf 66528306044981) (leaf 4243789))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)) (.fork (leaf 16512158879041675419) (leaf 4571545)))))) (.fork (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 4227345) (leaf 140200551833775))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 4522487) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 871577492225609515379708264480) (leaf 44025258081))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 121506840682651) (leaf 4456897)))) (.fork (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 437737251523) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 1267728283084220669928156954752) (leaf 89619526868995)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4342033) (leaf 734096635537178628))))) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 51272843340)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 4334095) (.fork (leaf 822053845287203942044074016780) (leaf 57252663))) (.fork (.fork (leaf 141304224751857) (leaf 16512123694669062235)) (.fork (leaf 56335047) (leaf 124801751228515)))))) (.fork (.fork (.fork (.fork (leaf 54319569) (.fork (leaf 4456911) (leaf 62127843418185))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 96210421866511)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 29140078338053)) (.fork (leaf 139104933028021) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 99513654517813))) (.fork (.fork (leaf 4505987) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339)))) (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 4243797) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 50467438656)) (.fork (leaf 452637237995) (leaf 134702322327605))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (.fork (leaf 432904823479) (leaf 911196409186092210184164016176))) (.fork (leaf 4538781) (.fork (leaf 467671458581) (leaf 131404458745903)))) (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 1208304440340565946931072008296) (leaf 460154348287))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 4292961) (leaf 679))) (.fork (.fork (leaf 34638307647519) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 4465183)))) (.fork (.fork (leaf 96210421899279) (.fork (leaf 945862961526514563876414799934) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))))) (.fork (.fork (.fork (.fork (leaf 53614971) (.fork (leaf 4555249) (leaf 132504104607917))) (.fork (.fork (leaf 68725987057749) (leaf 123709622395033)) (.fork (leaf 4407683) (leaf 4424137)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 72019286777859) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53332555735117))) (.fork (.fork (leaf 138004750229731) (leaf 4522393)) (.fork (leaf 124801482776643) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 53331750363153) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 16084238292916330507) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 101717107974297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43891023967) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852))) (.fork (leaf 57809787) (.fork (leaf 99517816152117) (leaf 39058595863)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 140203773255855) (leaf 88521223397525))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1148880900271092483464258715728) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 139105067032699) (leaf 124807791796355)))) (.fork (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 134702859460661))) (.fork (.fork (leaf 40266702889) (leaf 52642485)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 57072417) (.fork (leaf 131403384938543) (leaf 66526963769429))) (.fork (.fork (leaf 136904835670185) (leaf 88520954912905)) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 76424849481731))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))))) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 66524279136309) (leaf 4489713))) (.fork (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824)) (.fork (leaf 119311307448473) (leaf 107212249784323)))) (.fork (.fork (leaf 4211019) (.fork (leaf 1218209169838954549289179250796) (leaf 14844950634499))) (.fork (.fork (leaf 46574649350) (leaf 4440571)) (.fork (leaf 121510330671253) (leaf 454113813233)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 767577834835439091427274276902) (leaf 53221707))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 106115691323567) (leaf 136903762043093)))) (.fork (.fork (leaf 16084304263614980227) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 2163392811492445440261135065858036871672676356)) (.fork (leaf 445120127705) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (.fork (leaf 96211495673871) (leaf 15971647750865510403)) (.fork (leaf 457335431929) (leaf 649)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 123708011454617))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)))) (.fork (.fork (leaf 138005018534011) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 4243781) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 53025075))))) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 69823216607263)))) (.fork (.fork (leaf 443777786579) (.fork (leaf 66528440164409) (leaf 53331750412305))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 119311441272983) (leaf 53762445))) (.fork (.fork (leaf 69827109511223) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 99509896421429)))) (.fork (.fork (leaf 4465183) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 137997098901595) (leaf 72020360585219))))) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 437468783299) (leaf 66528305913909)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 4276569))) (.fork (.fork (leaf 141303419248833) (leaf 99517815234611)) (.fork (leaf 119311441666201) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 16408563441617887363) (.fork (leaf 132507057823917) (leaf 87421711769627))) (.fork (.fork (leaf 56515293) (leaf 4260113)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 7129) (.fork (leaf 1262776220732490710621275799678) (leaf 48933166964745))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 657) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4506065) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,64115552530061638333824441094178,8151543455042225578802253868,7150500046082505088912561639471,14183886583664690,7960519303591570732368105534,7824188272165554867971133516,3961659608259595000986059673678,127596536630518583381,24056914305658166284376,116292382422731106390105,8451416384296620163979120732,8448998237527640862274719838,8451416384296690532723298400,559878120757257931113495510918467712,147384471691,65881030035048251191742142430974099,8212023098997335974059544725,8151540208415268605921169558,3822993396831870252159535779991,4476666847251496850742610890904,4476647504438383016675815592089,36775956634,38923702427,40534511772,45366939805,49125494942,52884050079,53957922976,55568732322,56105668771,57179541668,58253414565,59327287462,59864223911,60401160360,62548906153,64159715498,64696651947,66307461292,66844397741,8653571245969781760964746436682851122103324846,1901354979504,1907260625073,127989809984170758323,15624128417435838,15575371702440127,1038482444534174224814274,8451416384314775299976958174,303476245283290184458277091,7824191961514369609881456868,14334971185565925,1761687081192,120541450474,122688147692,146312696045,150605435118,148996395247,145238757616,147384996081,149531693298,7824196683880852479526670579,7883155134685958769654730996,64115557366208791591405985304822,133426352376,114098213113,117432083801528930565,1344012992422486294958008871585589908982561201649193254,244597424051107799771622916636940865832,252573684006177816238196290913606439209,300707184747764437946913229520605905813126615354,8153984033592630577723019581,4482700129461215894136961126892461297983,63878578895476778484060454490433,148461097282,125910946115,150606221636,1840079802693,959924146214113622600290631,3644632100508856551023087980880,15324652449206612,1797660381527,15320253865824600,284474670196833211158710906693147595098,1031704150026294503215453,1798198038882,1798735696232,311057201673539447808240220712296157546,150605697387,148997968236,126769088193474859374,1846523040112,1852427899250,66797251107861371433813862617463,1834710438264,15223485031092609,14682453367886211,281811021314183953288591506789509632388,337644682622688423273093138116352283013,121467801659600867718,15474204284391815,15421421283807624,123125328636371276174,15131114779873679,69235813989854400959545846600081,64907355517322089671424339678335378,126764729727234609555,38682501290526603175637321275183071092642201,4721985020816235739213540194724495856029,3268289863133344097525284802974,70581075010332554258768285503906,1051739546661867618931110,567179788214572678761046820105851310,15025548778312113,127197027064102097340,3486193907448872446047302980031,148458738112,69927305056287634861903425376706,14928779943711171,122296565148254540228,135573836230,572681748346290966598018158214353360,127161046494980149714,1051739115552189626388947,40323728131240761338138923950674388,8398524109233535368553402837,8345329897430965788102201814,537896722544975642036990073309958615,126372767029025149400,545036269374745429988810294464549337,546821161033948034118286449349693914,3486301506421700759112461062619,38682441475266792854423040603865357403099621,4692738435204877347167925724912043528683,1051738754028333201691125,128386126751916298744,70580990671228353688033663226362,8451413137669663191098036731,15527370857255421,127165418155896869375]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1493679785931003283474652982993264538503294200236785287931620530798455515298649031413131819234028031167273457338962140378981842330953206401905294761792840213963372179850805150746302808144325742121765429434122564018705865846112769622813655001019564821952863117102846809446406239143929311192792555186141527814446242361118716527274420990400285935735834965067196645090987315644912629862442362394310408830866673308316898627591770332196807919866253637715770045351794654674010917976579228594340350628901095867184893536630725194956843787278269449612681648314308687050708131639240922476996149091828587069148436900725324776491877772974318307520820470997651575278515222611891653637619265135632898001237286258389407850176682504127855729166621007258560586968512252009720531100620051367926786760146783093517538963037887947918040063525583044433972558731878441753073567457343177825324468430083926726962455311855572628171798508406850852357380885384678073621909475067232537882735696402722746156599177600682150729009351972079773746716949585428505441252711685501120291367094051904682815538848799935406688315196136469283626041329566785626543138183007962236638859007160283897872311946936879655343250478241046975529876224823987127229187525246809302978032704506571202032789843428683116627593235113036792562751312806477942037591221229699273438350423131756951273248441798913210298740257164726649695839573253892128704962087208015008616089757338091128468239818225884834183817012102121222954098617531025740905799363791633600823493001156824196900055648340684025303096601105567391759665107534547885210299626063199108288473745496497459582981463841778699251296875995818459244721272406128771504059003396283937775967979512759717066656870567276974925672309041517662925288081573249387689953505405129227508668189247425198107927001433911172035818408973146390464652946876233929518398967859468385306871446605071681844201708965082093929917817942734349449533168016591678716904098847417865835087541971000451576379717700473101996473332714283570308502304198380855137908599097663925054094321092582971868601982473298630881603762360617895244860630803407692231932840696003422807280930260289809149930247139523105976406237818519563189962977199366184895245479981668414571647714733688420018615028868444772159976592911089907758285529322938810077498250347359903088312699460756069934501210960030282537768817326995920674022407172008618270740987471854452476823707411247193107488475278458843696210142063470286838915054483966814995651257701641439817185575132766670276561379089358129099623054166637213994591640193450641824238236692938421496599573777958303801322609698997134058605118158624776614691092735617853144005043015646381036502478813398439259201910812077535883396633825105239331209730916196183225698403514378994792397817501704352418812563632985453075679378540299724240918808914270549597129842980271733065242392517971616656996377807708663915618216020914353327152594159801889983656309240468158222810204218271636997038322253285347664139322519859099655239441973202200145673821518049997943428694522615247738742840306303546118196888371450859503378482430206340422743153425041264093189466325062220896746570541514398202092068384259792757126209580229635122622448323457470803794621267214399141216312558150804891658987020450458519993070509285230374376560468021991697651433492742525705769510773963770989729113143679406696954230171328378962374)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1041729071504341245628928,121503834854666342914,126764681347112178179,123918058929422537221,4971874301383395579727426818566,8451413137669733559842214408,244591987919667144500475095206665294350,121936281575574475279,150607008272,3367337155829698736964179202577,68800059097207241285037682954771,88066000728069408861265608118170708138271052141084,297765327136073586343406381270472593949,69235813985132034476676201386527,1870148244003,41945271053836209382297112546185765,15122317612913190,69907439983678096490954147074603,70581075010332608579074835452463,70581073804653415921418541830704,15623750214062643,271179793743935201531046476141237637691,145237971517,14981562944295486,120674974606304744000,69235813991036703948119510979141,4736615763168766612058005986942802563655,133427139145,93181479624075225660707078188822138465730928054863,69235815202176403069772645077587,69235818830280045900932190638678,549169008486529847832570688017601121,147387617890,14590089022247523,297767761025218769955777777254577214056,15623756119839337,121900248380509000298,4446932103659464068746516370028,82949852973047826185738552011429001487106198213230,76006292801014731719675900597689718104484476097137,110978513010882265485938,334986226591506927531424716490396045940,148457951862,546815317954541655062060997208642168,1045270882404120682926715,127596536656289436285,249914985150582943811691784691282252415,2463369707893980547608498782030503101582776654205584,1038482426519775446143635,297762730957926503398663511738679300756,244597423605445758851427121000583959189,69927249525980883532012458185367,24015571421208787734643801228251803,1798197318300,122296560900822831773,142011306654,1051739561584473791107743,14179337922351796,4333808425390441839823856019884061332172,34400759437766595860423767918940877,1845984662223,1038482372476579113145040,1614323379843377491646106243793,196739374185455023465907422772568724178,1845986104019,117468116996594406103,140938351320,42269611266746657269405941041074906,117432079554097222363,1031663868564554741027548,65232383593502352988512784847587,36218479286033110590524630516665866296130704102,1031694024579704590013161,133425566442,4480888184989352536492316854349790909163,2308641085631612934034811810755975228691183,36843219267795362675362925625846749074658047,244597423595527730689330853911855600384,8451637450077511537241461508,14836409692427013,200236474558579816371931846038268112725506325451531,69927251863552292394157164565266,311059554541992192645243296406311113495,37484250259842012506902998250787610,28052094519704157749233610829360390786532839853773698605231016003791590192,568964071288992016606545408835968682280052371059428468331322750570029634356278193540985623405227591963536,233962301564917945434110957298978952081,21587313894084924794892998480280251461684263717442641544898642717436128540142186981026819125074551014291528411511393335387668149113201245301085111,52245481902010381911058871601520284195701337755558380551455219958721209259590445617594849602727982227466090949818036132887090897557601690769476276882456254663087648164385791]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20543210689711597469175633867786558493418550671075616979854364599292739082878202400442036148368848435147336413001604339391423267886717695723295885548798294503148853445142109259027491425208754536872670034761442963145321533279891305834230925972110661451787527767500111281616072033020407275148234830259044078772762240955650275244955541749269581492259011690441070519355617818738761399729469786252301688879106178296839106253357337018338382443997682601468952863202812576689526752861316949438655687181781486784072414002848283713214305552006194538493565816758564267577640330686573108635964271153468883445182757884615339812332055746603759102569238058675852049956316629017015513069122062493549923918722609208079639854718972383306000535426895934817323097654986090465177894029380306500314726116414896188276286435252128577320077860413508832333212242621060217257543257587177753732217738304426983131305393640465349870463563101781717389625218212669075707548355018707607053801608142677771198492199226511194167231814945961771484453496787420137939630531922598335010097898058832790491605230086039810249542559926851657567223190527318273293417986917723694934401638451691618024202877003317063872479858787645968426028884265463196175229850522281217847325499716219427126397180824381792314752043732430453503859713838494824837788060807186782450168258588140729347018308280385859808177508788737116698680590782979795760043524672961949100492394938307496969576395436836990658062505082244681004476574604098165001742182504247938959894539139319947216220543988686450964376852507772434207849218167795444974393773684934325747219583256614366252199037342862612243344322954416051374405188261451881781111047094080589723766954148735491383724112131509724633672654487270492008406070111534054088573241603091748627969670883385897492930694290203808267404575878420079134505162635285977342928867729238033835459658010967527448801195348230083371743692107875995266214852723118142608363550159609983951827437086240123480170099449273155486151605294754298765407409993717250991305568537912812571901436537858568438307942719772881689733726915798429071933930307082105219646152233381507894932241086140397450925167833493079216753955643872012107665871196707842806025772445467148116687636868656254443725142668167564927574687129811765154560321674582022383779755258746644821699671621527630635419095647292397219917103586041181335596248742006203170281978470886509879871125702409324750858149667199409364041878086530348856838593203330786477405266316441316369096346472021450563972994303830949413192853817726755489261614739650890312409168086303795451085771544531038720594717414868649630567855162020818621452128636108496332561200680924997192212134878308104672142533204228319559436102086372514882418192587515870268469139472813949496115520093857070175335206079765776834306583952717231415500825211367470740437413058276535174853459391984734957341131710146548425276904844554235732342130254623794460126928056942025223193164948043293610152751819102319119100633007081861911855197041079105577113918600374205003518228553417856756742890295204006132651494051994281860114072573599154253209537313)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8615850366308346440286311870,312314923032578112712273334947278729534892361117205717981805601664268905431664617720645205493310827254856701136662436151356647412657657343]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 477095853494376594952053127555681696775452577490064334388586341740095671196937630854379698258723505077002809970666236411399624423753731907371684113337047582305196457506919565881033586403307329560948741268251949620606427842963435101465364916725789632607075765172479967170458531831255472543929642370493887209696303685154048040029982638520937788805250837419803382390822346476375681342560955672193677317650773357838692465227494468094272257791824079173223944032542858400609888265488707073367036334415322799720903206671712305223958321182861781843472690678017186509313329313869688657205395869309529724135737687973038081283028973024062353378493674658769937243546880765291969841091319859487598969860187590029682061878195385003682060212888347896250089785697215405839133970945792989400579452635577966504868952114699715591690200086642503924844008632634818105694253603014247351219907297126915123227560138942020393512998297535557486201370148424711499737661522528634571683610672579355579355319324757123619624623430404446148155149167361997231427011040508061006889427734459042259758824676932479127468249702612884939234493074747470181661992308252114657876103858620925710928543019190814597303383404220722426726277989272760032559674508030956905496566345840914749517454957732136219906136614962539625940772235748491063458963486576131927619066436712576664050899964506352749253218697130236567302795396732787076825645754942254779535664321560955404139305651008714090633625068329278924340138878254732150843595559932355383449284859516341030138257241885370138385099028176543195970298930180905273407833974195922108688301975667344500814227156372989531604324669801713354211026076315216385266843598040577023971095648675749276878239830345927663982207418359299017899375036394989789681010421302382704088080542578676389674456097827390729549564814788656638780263404043666830677443819677085302598537561180350183466247303428960710923514067382478787010508568661582490437514647682335179567658168291451509428610462521014745034348617255609481011768292887027759875954775945229159528911913487159086775894256428597995938128128270268760390193725440133154440218286180227737849105370161231013229406174112812977597392200861228159849053531286797647671615083894102773440559554681484477616315813137716273318334131813255196114611685138732863906157640128076825446413102723284571291260152128665279097582822043721918615141723784867659986482809194271372819281736102504499734207455922189932546024845539585339655773049160148448993201198400104340607614598631412777477490679059839341330600626524635450047494967967905817372596186102737189814262414672085001718535124598152625296681906193464509846852618918010731896698086400718904922982057040)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4833217762395335503453115127343,35977503702285459333110634088169401569351222,20991069220407744290404529158834241568423668857238616024982424281156788425967124144894008368824879413720287629133656767960752,4991683760158820886944415487665,25151445798269497118827035401328312,300704310042328689858773890931922322235276236478,528804518394070457667256118086309571,7882216121157062776634578631,7991019444922379402358134476,7882216121156992407890400987,35977478446791121686554807023768491144615649,302755771707583893187209841701433713294391219941,128386078372599273192,35977478446791200914717321288106084688565999,302755771707584542224317158554887279606432372468,8156659550091542019687159550,37186161414094245587537591856772201964476162,37305940807250415926676699718588184374908675,37425720200406586265815807580404166785341188,37545499593562756604954915442220149195773701,15276268031678214,8318655609919902329097787152,8292059241888380487254251281,14735224557115158,373572926939855612847598104789332007493302650327950485831642093342,124314375698778887969,147385456419,559878120757249813249022404493907755,2983761301602418129482976809117070361892656,2177967339659789561440058879420840522782516,4338039321449963725856814864181,4337971620718603565688125331254,274454940333379726998607677,37971137029051781328765050830296894,4833217761362263787724288038719,148459984704,123918058931033347906,4912455596463784758257938601795,297767842154853557047076794422966359877,303467979844908465599125322,1535223380142029082566175332171,8451637449356935600889206604,150883199098559647361244460374883931981,38682441475266792854423040459743572257478478,4199311454362698736779508881231,2931588308253025844315112642385,29857420400348812579478538015905618,30506536735829361033118351235913555,40891873363221060489675868710016853,37970849813664483375029323816408918,34400759437766595860423767918647127,244591987919674399236038446894653282136,24015403004543931401038843736168281,297767842154857184562459473043582359386,3961659608259324778411347679068,4912437462133768681051288770397,321692972949234104031969997296585807710,4595523601084369933857034868575,190092179422203101527254319251832903521,2693854246634682870958395889506,236621000826574076888484617188686305123,3644650234838908665829292250980,3248480404358026903089244673893,4595504256057592763350442841958,3486193907448908483640414967655,3486193907448872446047302981480,3644650234838872628229737813865,3644650234838908665822849800042,3307908780684086572791647115115,332327446071478709594743429250420479852,3723878398533908756916214699885,3486193907448908483642562451310,3486193907448908483642564024175,3486156430305742534773857851248,3486193907448908474844321945457,4991683760158784831759117457266,4991683760158820886948710455155,3070166259093691435659924543348,288462110706147077643479683010251003765,3723878398533908756920509667190,4635142516864261006841076127607,4991675297235325671585865275256,273838817444890227954842297307277170553,3406956072347351475513652418426,327010534009101211001715308070612408188,3961620920271913868842934474621,3961659608259595000986596546430,3961659608259595000986596677503,4575694797429831507103957063552,4575714140242945341170752362369,4912455596463820795857493038978,4912455596463820787054957565827,4912455596463820795857494087556,4912455596463820795851050588037,29856974738307892383682901658998662,28558900489821458297975682296747911,10750244229500660261384961928487635270785046408,10125714474249002219938788087332641783094024073,24442929023264137740714336674593275479185659786,117023070021413377932,958948245615970334414733,539681574590096989034297431423129486,1762224019343,1774036621200,1810548299665,1834173503378,1881960847251,1894310385556,44461379309302662587322272380753813,44785977091124784314196519618746262,44786076203709068153779755927017367,44461557650050641426996599906441112,372204610532911740553959383720701826969,350928766912177922148614973545754597274,578212002633638396551788109022762907,350930876540270651635100593584320812956,38803245693227757678421519636638503999543197,4736724327786593931330864671223300691870,350936555694264008684753275828303763359,146312173472,146312959905,5397653126802873961831221794723,44217990394058842542234905365321637,44218069622222537542325996582737831,44218049870799285927118155486926761,44218168734806821381909232891008939,64551321932919595932099828455342,7883151592712914041070688177,139865528242,139865724851,139865790388,139866052533,2836760639152245844196677129530331121489847,42269789607494636109080268566763449,138791983034,138792114107,343625801717446971383782336996761868221,145236924350,145240070079,43893650181148394655126076870432705,5556109451831402637018309695427,45516143836856244449458620665042885,142551586758,142551324615,144158791624,144159578057,147384408010,147387553739,44542588175880964269109152603314125,148459657166,148460050383,148460836816,5476881289317138299424765745106,44867027501375695995801217406474196,44867086978116139380684467528079318,148998232023,148998494168,140939925465,140940974042,142014453723,547221897164575450549104420306556892,126332283006326478813,69235813992955435547764557420512,2496253717714153928288890055536552801605760464295906,2496253896120115516533875192658002261251169210963940,123125328637445150694,167569803097213900225453922884848087087507776104275428612074,36962998660951939142250800645802330245306349,124314472455802132462,127989809983096887279,8615846824533484254498002928,123125280256248846322,2480176932285131070228645258418431277741548796844021,36843219267795729181776880734129774940723193,36843219267795768795858137866298572786440189,2512330503333736242756608294378606104290088842270719]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6331746075946818422186717441216415621261965270908356992245132395901236221509052495299350203283244491797626204797095474923770987622981408019883929986462028311531761731082518401338322980782669506925133448619860681960140287757791594337523197200143702569068610015287782476265017160165153654788029244789117877101515106960828961686106841963109062217432201338191425536773012959459774792864269958077683938798933204338004180206398858660698817085570481328991447581220497397268173225296716370992859834838588071995624525875614755484167314666357413013522877393925094824845968630604942980690277009848208032396136830101383220979702770977914682974362705072543643416313423608981816832514425953579135614937672970220907099803573879536935396987252201614995588601538186443907747043561398934838346207009797324754519076728636742758797621853674684224790286595656171475040269423933949130705379652444393282728911674281929906528031101848678869830646123360904815733138958557861653088783695013428272001716495363081134969739826777283873148734395253397005994499417615504156461260228263723186571425269479252415402138081184302555220906057834413880665142976843474113841873284821776597910871062846606141558684408009749553263216406225471892798304151467623258239094203009527769797979727355411496491856532661861569478493351951198335825679040285188109070811208147004241478670899010418120216889441672165640154957794151696541813555897481338709658520261517110295620507293360127370243443712807915137866399466414556890605069342616855844247264006903084501371512780118041407489377268846941273480156952378483061222200658029180669811588993012428033039948897256961181789895585173514483637426375437844071388928732792963811591960462250138680382930008183790632730267381142315996374168401663542179789261328374871968168344654339894271557559688866132976607491590753304127136657655965937959640702934068933441104404916195640368351951338174523954043300709625460024596473534707003234300728586189107265249426847209567014162669418615700273138083527955040623627812446131018258405632846993023608573165099807180784896290231595705229070631918593214498026202061041881562337476545810301894630704360567092064087491942847706879391165040366353777593456474436426601436446425463542708392949495491023091676124739156931642601305592257905509421853597759034266125825913256140334684055476137276123313114036870232392236173228515228186981459811949424675252103208436822037819640364770560712319833521061242580485042147267608361578168391222586197877058501771429980146238713187901295256035660726023334526058536520743477212700095235424178747315532357976229731936503470196893167204359502567716112726899109352781047636767055261464649241424114419143299764484097664758137833779643538749148825136829296093007697217229128015077879610110507872397584388027434893540203273671924329196157705370583556225425936790979394280594167358686423892371713737171569340614408412345504169498848783424351951896970727397537776156667430748027741233984442267067592383571398932110871633833839958146656641108508422636172686588208771275582658820934111394787184341475435995063824461913975983752222548632826759900179661241724023823733431078150545178292047001208250302723968395208886359641993335942863313134132208591684318222563744208744287227297326790284986533144096535003042027556300887640167280948565644732222655544443317311004186014027794131568415802837408167432431406943209692540375628912030416092481939700507513254062951927719074018914452053488081308148788992100733152763024205339295514280533509353182580183210426382809830646223685729848138954664233273412018635297)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [554523564621892117937061686239762433,554523564621893003380777224298436611,124710789224084609032,125539504332078913546,169727598728043273020329106448978809183178128127600724383758,125539552713275217936,4586521565253371375722615702271308929043,127125013299914676245,127989761602974455830,119053577583770802200,119089610778836277274,4450268961222192089024579114300824819742,120711007801370220577,543652193074331871110774166021543971,300704261058283365658200983208456901930193721381,36472992052585609469737219363277668569782313,3049092192575986951805936803254530428999723,2967424424514961720574726897470906058250286,3010980567480841843898038847222172389316657,4476666850645769824497083455539,4476665639506340921022762555445,281816538773390250736617320422144317495,38620203875945421084130091742369853,34401264526975211570229864595396671,34401264526975211570229864594413633,34400789154372610601545474997753923,297767842154864438117377160818630596676,297767842154864438560189097180766672965,26773998937976510772478590708947014,26286993318060046824709804441835592,40729594281769365617581106337093706,40729594281769217737377141439010891,3016409130152912936394855333744603726452815,3005544026357473576047363135114132470995027,3049100169323353699370675084865398802061397,2967408469316297797656129390274429104003160,362234994638955640049776236956856424539,2967432401262328468139465179081774431311969,2836744687442572381413774947629590805649508,3054520755248058044302753289776961766135911,2989207814126987973786964487987984642775146,3021877579969678622293605116270857345144941,1388512248159575844715641113946952346638447,64571128972070332802779479939193,4363867356515356267291932000070494460036,679505462517446595067494174408771944686147644592068744,82946730465779178694720296834473579252637996521609,128285350109823019194969492106852178063,220668399459952862018772237913366632593,269850890078505622205132797574035642514,34400878286055439148925267734698131,528804409455347000391673335494318240,8533844406189608695457749157,271180036964486970131713954655714941094,1051738321682768973371566,81963795899049060263582316836150626851599763541182996311447729,10005346179083137239206825704513470441249777844325100296371,1200322533848503397653905543565075848527577961305217207,121467608145554380985,8151546701669182551683340475,69909257002875334939249959606461,8615847119681389467405228222,291121621600943313329662244648699140298,124843250487713862627528205903084436530079755598651300040996438457907778844003133746321646,68344497162750221343874805242097,36707051152386008302401052308707140767521011,29856974733472189069246165476153589,308643168439995572018623071390551075393202395382,64551307423889227499460477688055,8315993670693051880072976637,8534839054684247048303483137,28558900526089675608296515823442178,50956248411114433842665334117333508489997912910110118244032803444668920720875690253,70580908382810644895949970020624,20718694437307181006425890701602000440075559299297941779,40242687687381390667784776989448469,96083462662540210547950556245478325559665101055193411462029822620244253,559878120758468183801602772959041827,294729615913700472568954396378578357599323920678,390026364912907517489809654358020985992073525186531647348519213357,36472992052585668895694808339989382037313838,559878120776602071095822210579634479,281815159470450015470008697354968144176,44866611522087620568610942036580658,2439314167962716772951626198374783740025139,34401432944848993723449451262187828,565394975812547989158280073147685175,8424816769656296485252340025,8478009210553350222332926268,658560318515705160008296009703722559315198462221195582,37676168022460396974924851291473948188973375,29856974723800044138097053927774529,1425324181534500248138578255736946670711621548733801192987390331266610483778709369746954319133967795779544472783866392478044026673474,22068053987224314990913578076608836,20718701016517641870320270384499207982303072550203267398,221990243905959997540595032722611050824,4333808419854371565697646094834919905611,528967173823801945143848164695054669,4333295112513194254597335537711774374224,1041729107541934894618961,1048517509358860717889874,69909257002875335211928843458900,576495772315336434556851234006440277,8507248038050141200851736920,38803245693227757678420338630653635521321306,787004677630720081713821830928806681634349830763127071250232884286506244459,567244099596145945448374876422084973,124710692467061365103,124710595710038120816,2382256366983988522483065169137367354320501071780224,10750244229500660261384961928487635275348449665,19721992341941900602135886924655322919983420502758758786,82948916053143509981292812075308981021340789217673,329668746621658107806823773807790528909,169752217437769039745943613618941053691147401288554154301846,93546453385868145615297075396640019069253812492750,6060115266088841754590136422146401018150077050353809310710288295430113612995026,2529419430956041905463814475575680474331750831593946,20718692611991197409687265787625812616377482484857805281,68560266232704719419555097450979,27585225986601521151303505958017508,174235018363332181715398833142282863406668155483482626169321,28558900489820572638091760171457002,307071221517524085315119916800511416813,20718701016250032927937902906793525808113604437083265518,1022704964880536455749310060864863760385245878700113733431261674926145888083106243742688975343,308768000409546273543840592496211931698878585331,69909260629505039838295317289462,2529137772163041626315950669954843359016132066515447,297767842154853557047076814216054708728,173989520115619397445864389649417496643229757891467712614503472069913005987427782487166368955375081901289374712046950452362844666,297767842154857184562441458645072878075,13756446302973850463474716114629110561622202650696199543294,5556126378859164795056668678655]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16299692653872020592874403714188940420480975135286613245668315296007602161799680783928805136037813364702730834943435079713308409571117533786745778176428949354595689377687195683163138748703068873503901141317538578062536208110959220258144856504929886928503647841090897964531533212946804795003391748296755984343769104978795634955868318811713784630692273846262238342988058842906738407813417348655613315487396965613160434526177683116621383939164957771482506956433810679276753389230606398636508952577006987294181132835225910405014403438910428128812714780596824391064503428677543936941809097105592984673300757047770634617875413780945451002125209441354614738395130043449119087108764825784323520302021226654668409297482726250727837510047800897799401465997307636621784344696640798069552263549671187444168980581688707024296805955451977755007086212028729610452574591486529225575175015763425550385607479198913934280007044540861409954413421497974514595557839107328084168120559629541662588982876063734505288096272167678289184345927156975756882572571425435486350613085503658680756761935530061591862257633872354793773043883019959089670831344826276822798777306469847901544495316574068361623881102676983445715866269666837538525819644351903647366495446739933945961179756249037098412553355776799225320861577230310949176067654257432906966545259170589720062819667314203013246026528301851657121811374888127751190935241453606684757884226587781398896485022018796494765127933304259880019931611840788633207916914152651517395628964341902984617089985742620953512722819855927216305737482598999888107730784856988449755681019695841385216678293717572144021946120590099600579718899766150601979320230031339498169490642066570868558387005470992633368184234600966909235365249275906012583221342476869749699362813795875291972707873532039790583518941034708182425609502714796260414446177176511890578339618802122458288864912227601319722572471780754760381410189694578658749381643775752437319409254683432690955359406068165232174709283512106601350679085805905968990266282860028606289845462307413710181522521599930506600850514255782051835127007467568013233531521651796252893462413175662434279867838851654709795150361145701041214380534850602651193881412391508079269156810401310998340863690955722998704580524087200215254102756000592197909258750748109582392113445020851258067532031963545619695364459856150010404010494527919181673522317010681995656875470561315196791276231022165567845926333919414144047032749766283969857747022192561975102896926186400255565355190964454048877372735612571491194086713617071320200567721221449830014886994295630972843446890862434368587000197523539126543263753950815099893479795453005498292705777524960694603830170052323245772803464013147589727667261828996099544399238019470856460123741452310243700034929612885398187354671532544015387440917782545493124775514892554511920273241287322218462840138139253107917324487108936006822011486946884297176040261200889561719470886828547838966739953230775167665676293330062403361449635862811871663915286801067797090400866079843925539129349461627844671361894160926395711487166929446871620742116241871018680095139628656691098883520083361089932901254753329306594065616537874886435403031584231533497778573827265092945138483013662062598353390206093801263593183859240054681508786163632339675482543458637258574379298367603826)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10750195229504924530900638385899874640948468227,373572926939855612847598104789332007572536858061608706929765227012,265864991200709287721135983646033287685,6263453633561389858877768729445335106221065293929111142376708555643949078911507,38803245693227757678422257308210083428473455,28558593474646200765710439315118817,22068054025910384210657657361930978,20721706229928632769135362788909023146701995238279781100,38390557897395606098046683747449793654623867536230291705952113053033918368471691086172408456530083470492547256229424461879474208742222,8749527608015128768870730587347094733974114290980787759312509719814884702389266774739290173371578461010959490609945449,1416527540005099299469572852669983136495244729829191397912195240250513271602589473223184070991299655187394611928039087071036607484092186644030171079875583]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 49905617575514399154084830673097932923244485860277079674383657584334470755187717878942215801979568924159005961785937484980732468091591012684291743627014201425663879886970325397583410495800110058775356246624654936239633080708990130723506690571239342503521683781143755541588398577533869713478895092732592898569777878400510698418253213943122635643132117699074591682632858984614618220797265957362787982389801049979050227642759003768392976585813054824540077638053315718522749242064108578716547312939901748831043873203061666580416837871427578823990880552996816614182226024859123978072467593844481118553012177530934043585699832165691667375199557349737014475722045615046729553312644403513586956556593009900071308048546412129202527404398810756007631249203512755178695724569415335714229645884776407919968527089393327583541423989937982576355448105328570414893824509766978744369798332930656258204086436090810035370493315257125597093238326397577044645949679873990507965716237554780330579825545412159506272977062189413276183806484077950053889874112648273261173573255479464958412279700493903419054203689362314533000682150193388300787505147830427621491950537449510549677654531259569186278836006159356254528930394143640513403352212895549299138623429599072638787113490523845192553296161458564181249509218485246250063282972855955257301456428097851213438521467526749997804561976821108334763980898797363937363313556191382935231591218362303900792146974814934544477973893910186321443180775516890517817291691414814837172442610433037615443721744399506730297072225236709643681337133102608046181932295054128947924152612575626492158600460730317903438041987697289709131991604697028005117020403069168379618060879658282248381684654671444532972433126828929539112564349259516099630462151380040686428737672498906476554388710036314972558234928597033922662340581081851878855239399635556452497079419474226707798040207772158688650677271585158705775713628311298936121247433193907446357338836892268968220599681711941634960722140077889670390913504320221965951991493510379011154136138371868012004842618756011555913536314881448262268577740539085851106646807508111070487511358393645689051128750631538537724842334617670623592073003687853231281018493861015301925023276809270518359369562643284344728076074562458171516992988533630303100124351546259317872049041834750613222039614590597100732711252109026634118174168094769864634906678401613531183622051747253104446472342076618639780920324176780327239038677806038691983252801257887443226262965989710414506730145569756593482042571762565248337198830051001429151107218667001010904088090871625152854850752331636058661104520717863186455816648019403744898416138867853683625119811364277551263504401899702219038852487816219339291028040286154431620531712010506605548294033781200533848657)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4686890787590770157465194863470222715593591364932911350372217401545444304720678197387172478236517144518754336999415799436070198325,4686347399584424572515464324639867389480452580106162670860412225297086563065536626438295751916690381838004871360774923397112110233,2967432401262328474184832146917868686908571,20251760376883621898156206927790952786993647908567489692,20251760376883621898156206927790952786993647908567489742,3420613990566844532621941188583399077090893258385737771796415743008954619132089292011183320,1880497355411544858338203731439815672561566395084183889136690266912739588560014080321279147046917479734,4686347399584424572515464324639867389480452580106162670860412225297086563065545605904355512984219825277617080203647689446656154987,11795250369811369612728599452630065839848277024834868932781387796484296480494126440331682516464256238498126360695824267095173201189121012516668028312222801323,4686347399584424572515464324639867389480452580106236780511732550419179488338829473542382371671875903203980010037859364477539032539,38390557897395828038467728204292659398150517311187438672781260522812330674562517748298189915658554251289826930838626520428895040282111]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 412947280526768993680678994542130545683567060554078860127964058106525729131658162038956133229209086484251510997022247354027366139029222538001630473547084699512452581901834487424591682346719214529353382014459077008718882988386412606795096711240752171641510133678293301291725189705062971631722694038147494743151033226525788609496920645607825748740915967042008393476991565267410323930692432234418123383762825585819001167209468932941691514401880371343545836792309913635396634149509397615427651173306104052796886861871551357074449266059500387604216609714175922082810666786553057037266485388961721114144640430012007016792242519416521729519687058220462643862183272427782212841034621708021754109365091586003869476239283633998101224646978937244782008216870581171692874950971015815927718624423460925072137581292883795741007272118930585022836321627083895215223504816083885853018486429248510553527661174690415529775602569771217823516717775980390303084818413483461694710838348570088004336373872349170916157477022980726375485282766697050018458080972470146166395068643257824416196580526460452776612336169598781187873514303592623609576504164268431925620002692318917673822287836479146756840504382020004783939519585016783789416176635189907228386158947514214048425580606657016370454192061594605197129368099855112509973622973664767642455329123606106606917955686191191230662491206119059058226162150726100140247310586878639939336280518324982580341550899728634983932056639710760976036524740076041303275841695165346716384874556976361547260819305194180922316937171234236111696459404053361822869645869640321469128334348387355573511827270378670194790915080703869191529863862657668793637981189599887582333514889939499602138083687742900126731244172437766652549077030146384772459168254576068215430926931965087651446827878370676625550720851769729234994291010394352858000440935715964515205410902513057371456975737285475626288825132997135894391849356294188463657379488211371603338810731176008341267633399551500240053034778794798424934473968434344121200666918747720620646013261681237788171995325367153283739642216314966353909413752481380257967303168552743698418654820390788044140989359468701306666739672997167022396363209731031170790680843919054908504194681660928798622005479739346666579349834241880358071442082872868320995491924011750013862233764817871661717980193994523234693527801442378563873271657618337258867991113129053054438298151529483507468476524617322372431184005595336269822452056583776839898678139789032518070009278036903531193996133634291397801712942227306492472993061920108320252857938613657800054801330810096710886985575435440458200029499487368200295079611978582020734344949186939220971003009960376211043243443553933601403008571964802437029469876407508632734280057992861681582601374437753344)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [173989520256838650279129477801176343802150728744736315643556037018256436316582214673823090362347025550437842675925455583871868567,173989520337533958969345371227923817927244849817539621669469271794214541208477452861849377694523442840442149908297429708020227736,570911811031785120832488057880518300,2439272291520546181833897151003737662168769,69832011851405051812447178779823914081404029935045711343627095911133695958279335293369547331621461502660827261939354803967,570911811031784087796805531636145922,2529137504554099243948472964272669169548018946514691,2529137682960060832193458101394118629193427693182743,2532094848803129578217708127079777949725026203367545792355832012447024103982268189119299137832949304075034297701368962840,28558900518836120726619956614012721,29856974740725743986883362989514557,28558900518836120690591159595048927,2603980011265027247874289103612081790124677924921317,20742921001395237302918147754111495013259524417605704624870101428116909513075856447161025537186373131615597269641058796543978,303281490856710632256540854528880423863930626085943009652354770092821761050142711779526440142929233112051349327548512722512617454,154937015138809254694170919531910883788521989447665,6261870096556031607330743105249101736976723028730902198179002047828308885872631,441509910226487389671259109832189229340467368258051909173155737235742166982649,3022540343529515443480301169224521863327409137688196829439560109537999889102098780180445022322474654931925932823369904402926645551103]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 84815331180068275922025395173573191814669254333797180889467943090515457595702959965860106771420888009591931953534507708395419019032569747038204111530610000875225485045053843830329773299421383427948141818684782969124121781933089561644419978767913766879203242915957140104027661927819968030556901704447172568252304455981251312233587988295506129444819299671725927870700727496856152434922360227313605124674262763733612168751338540277701899200610784471952479171285103960762403113698042047076302626998255635783433982852155118884555042648491938304499947818485028042988760352598285920779442011521599524841386109879866061236400735660597302887568507179749986533331203083622606436158638051022139960436707401661283232542664667473022541061544268012698573948055915116914386045133689515724348503252510958543565817794196907986048617884403316224359562722897055031956156266929104685199843710047768766542825737508669926651980392746735544217490647013256814913781422612932218582838321727689625092628462513721714784339560341330238796287390731085562387236470061792702021012710107323487322015516268120642155891402105018943161621378256493781684062805515243995444567359990345917114542200966251871617149947636380623733204673373738891487931506726494926940468747527095242022144187223458378150638842458317591511732239984903200059501090064118598140301441791511233499110829355116218227074018471533696556442987543307960560723152935754046612579616124019899054766695116574335688844187840055890312278735112453306009045106093012377852112843580559539222271071574586013644578236617373291199294638137443645466145901668719094343888686432992952951361321484609122429743605728635952956455977913135404416083135702027206151085445525133497031969125993290185292646918440128476818455528001636237640488135582941576838684032084661435977624564949596043979146760725683329012432591588602864101624730945037490218791841819964044034379629382678871290402184796383673604285752926555727880100061499555392883911805798134047667755243350806436578408598466978070989443506994470893091461020597449430499411936036930510244448175632561983816453630029354675551244502381778182869084913974884875999814576717956520352123588654988606362407520639800650178055917748564156160041320482659461802141217146538650598145464285476692940005461126117505553876698865417388372335241034131459012329558242554614552856942487530853859807230404093648376162925451969110408913170976382367780257808404102488004206267178634660668420666927034551214073990236572372227038807050169324114112655036233056999383261926025920965517440599518778676051720758859866301849251848964028486971869075286319474830671139842617771413836826466693034644597527789001544426843928370190615996925986507667793955101927997528454127556808295147778824920372641235336810139820437432498404846308830137393750121922626115864770669787693612483734110499983868736016810234944070762903029564044)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [297762730888598233683335595109912682588,4736714105253993813023297030399788982380,317620749647430401280254053907594785046408110313495454198063177866,317618740827749517847076151343322163489963219025254687894250725746,309093609473038275583358820589058026868982871045799382350890309854211316086893287380219283984131446930154254468489587,528804409455347000355631344335823221,8151539913789796376506343800,2967429076082324603288062675563905038328185,2463368503659184344825584066261560971622729140871548,4333295112513194257991554461672841355656,8609122225337674333951574607970674652257198477,40323728131241499334022461970915726,34400957517845468795921689612591504,34400957528725801172453352184947100,8615833542823565050775151006,27098418445551609776146908988252575,8369199392273023774923530657,4331966777151479587148907549510984638884,64558970806875445844554490683814,123125231877737226663,24015403003335005581428613681815981,69235817621356081910089396625846,70580937397474190655024633323964,8533844848983805534307721661,70580937397621764607614309736899,29856974723800339592255804840255946,2941500292524812669680147243468,13364714111732348604591701054101844184423554263557134721485,3644650234838314113696827482575,64551321932034152465048713404880,22068044119972070678404813124149714,2529137236972380781866418316431299292170570606682587,8507037007568299095548764636,50825570873219363730109463820881339865400471179111684944798180,1312285672546467313435931046814065299562981,578199712603116866558250497722917350,20721003976919839213446527407786328362373642146740806121,572047154993382742097623937904780673802227644742834491883663443405069464462064939205718279102813046709091472259124120577483263]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 27179272451701158077520506201554727265760601625601912056330950085064698944614368551748081044816724719513631481475526188778170775566708276240158925190507197055770244343036366685063784486885904662301784462101549065988204903032849632362341122641867242431495506895367835984062055812539008766853907737356053400411599183586024945712279140089709138116348657318395994643850152674046066418844267162816197867637532067651951329219389316831829756657335259068075969393214546436679916443374574322058471118651448164843673897609291416210809157128282364767951634368133247392337513217181312373581637436642221492824775908758282191743107741107932585899739276741636859431686596985103569481974113522288665843654033202121236229038037311509273930888865390274412470723771147519406613814103283288836135161099394763321786269998184206181534950211996275049122399952674212247060041187634558636509714000968288460018662054738234527115781532636152348491085924570831133951029863487635536291991547515576878319056031724011490810935933966577814291086261005060714710323840817081311186970771877586972000872595061137492950144192360044373465783423230461134393999072996793360512039176039876192301828851990841411552556674981045431245825270066956991944209372290915932456844780912638710871467185702899275219395554441404713040394321517553060751032998608106693307270582342286516385161546683308182204832355874177268013012744577066048011524858936338904324611992844507847994215269898807507977598165372896621248398834399881828795182910225613912605049434898164036900514307402374731594631316934949157599097435847449093389351936603949598013878418196913979392557966913081183467480080499990567325172503742817883740229794872323123243279425113125774855963495521341124536589200066725101013562165778412463797097540134388050443287307187578558113463479221556700888040944434098510599652264288014597990425510440836279950066402417890390536915568751334719324673114596704219295375448909345951434521904099043345376652779522771601739509940491549129524013466887059181792086263200047549545708441233664178492124802760451364167418881649062068242834215098198635100996939120912653425233924393509056114705343362353437634231611665821344358626910570466375472089396650007163871197515650399678711650091663728123582890695792500074198315697300625832709731428622176432555184981026998215584372799500480820909721770898995005600407282800027998527781750319049995617581914752392487171519079107474852243089612565538331033333986914285351123127169776114118645855553121766815072778772522288943923959020028163516787795001545688125986986255839178417719705469204237065921895645277955920946936052119816901063511350089337876626571858615058129803109237744135342717529382817944370783415188297025991899874126229578911459898216192619371408491388722489274425463974714454730868059271154325667301991235701914137544952494563740325176970363181264752742724176056707428236440622888008173209949304169358557817615777899792417309683517479176203034125)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4736724327786591513478630894235364532807,40242836255903469238386615511425608,129097012334849480386295763230951136834400632381336218488488127325522413468698236802574531970855461031323476567,4331966614783264034478430706935990952580,297767842768886324823196555219233153669,1341088528850454624852004050854095286496013145727279754,249909548939921379580945111863378223755,29856974740725743986936139547648652,3367343201196612512266693288592,1631358829650352800327723979126577397204865651989127826,2931567749430542671314674819732,2439314162932590058354257566241443509445269,8424813521750158885031617181,2967431071953203042390838193902156728083102,2983764625565408088637080175058881602232992,3005542697048348150298736149934514767766177,294861819739838462502290503202071885714492859042,130748331338362331874655554275524173460034523413900419073344827110039416954109792088009568214153089307868504739,1057562725076209914086324884745527665080842690893283615546883277535312835678398286803043065716922491294957829202596,307796251955655624590785868737170799366794748581,38312214258677607993025849657743033727034022,6242850098655195998223408347824985581975899037335076956621617764615643187258027,570911811031785120832593610996785838,34401264547526950503678560564978352,160191122137019935722159551613045088947,29856974738309073029397391865193140,2521466940747445184735869475533181681845990113256130,13266041754915106039705326990997523681888475307490235228870,1038482426398829167846087,528804538226498973040638127528583880,547040583436076213825591838753268425,4199325962653197797241613722314,362235157135993127840170233060392805067,4199335635830786269336103494349,36348613544293647046421249882333902,69691383182590831029883487757007,291121621600943313329644225852143149776,34401264583795167904051596503589585,2693853041988778158984962548434,249909548939921379581107241449963561683,29856974733472189069246165207655124,3307912407904249240252308234965,29856974740725743986883362721014486,1050918240397635589228058185174552110179031,40891873363220322565869724802786008,126764632968600560345,26773998929514030035090420015407838,35498359543234642780841509158991834717987551,757360024351121108634705951679852368170031332208780003,570245937177465708794812574802558865959269230441232218124833238617662996475437666216998700850076251521561577962360351649538795,1418091169582039409928548639903269593411019219286009037665968877,4912451969686253803995791794928,8533844848983805534306935538,93025709043655674522577036281909196762384581065792955616323770612818677,8774372287066949562237487718992285173990773245373427431564148055696550856658773485784922643092719368289185338119791352,583287600298283480776603022431868743129926302276504301759579752961255064454855657338936641776487156085110431346456665025258238,71879655310622155934434143401185965755244270492582714212160909035406284135171342457765530565234868077696937383862760219395,71879655309419280076792829040400550178339768459987569589571340558687709607292695611669949289323697628389287029660390105864,4823762012748654050936061688621854058356246586267058527327040527709951819290671537872249600181522437360128859249752312547014451983,169927083291389162438092192814874866792570259948513016684707264902560898141184526155072109571604350171331944332831767784878875411,4823762260674915400262791221853615003026766051684963073019679986628533069002199951370128428652348634082379117389769163127734248213,588838146411231290790068420692089217153798004878190717700463189951014503688824570911689746740864631487249777061793063120249623,4762839094513625028295218681354958669365506589814988964624044096613883243078471548249302142994287861591351016711816090592663937816,68470278517257658579512748258635694917545204072487533274112241151847051787623175294832131294250823231600037062155484373789,570245937191012102962794748885833680881988332529293384111495944643154646758207318700572920775381502026054367438096825680241440,528966856911151888086497790519255848,313898260708782545712209878884870376852080665386,129500668095365595795355088116079337912173405820115944936412078973356403346498116605894064718486740774059877163,2447291985643099894854608605939180988251621426307886,20743082436344684942875495531297294035952156306546105351052573273212365792411281969807306780888374192449149943449742483759924,71887843542439751766905850364565604981100419741932556742878711587733619904075963763563074138547789123574545663146697270069,4823762508560804469892802495747335654842256731495065488282177573813635537658476441338069970851553864992577873768078453767302914874,71887704404105370748901132004205251348964170554103257911770165395322536161370958164038102581920076561216189064741606499135,5659067615510862533468183086515558427501930744567319155375851256618095763018213892649312486143720589602501703271505306437,737268005475826293978226111808076953427537776096138680070784688970,71879655309419280076792829040400550178339768459987569589564757736940299940058811193018500507776370068049346804553894437710,11419370053895838861995490939502920824040465238,4823762508560814320394351594367138724602281767398516758216995190175302524731827502768512845154206718559141594996988655424300491615,93546855033423901963948141558262691513805565305698,11010178381725551038460144660317675635588444486701069476707,4823762508560814322499067776915027633905239089298363404995600381293264562193472813507699436067806748089071180153166102454918554470,30506011840789780536677429768102759,4823762012667948890842034334325575155270017857406636107151608175468588441543109184138997676202107629468332695852314211860458087275,1631361387635002802742304345586505555779840617553240940,560908521613374739285209750957502776579097782715622135172447161543712892599397931799200609918502112906880806633512535029031810,560974005885931811404879126159522888963533352805376611536499168553798554649490430452823143847816971233010966699222181332755331,368942857983463331235983566673263923678732348477452891415217847823597506341088686316360702557253533724345577226461207213929243524,4580747261503900359555030095440128649974913087260053186009539524713574967988780755969224882427284662038751102175430386968944550789,575782280912390102730122883081182163408443655866831847779736036652965992470393737322206796992688779570764693521744300901245830,25122755452487657525002450315871453126934258040596747523660602886643058052729639713151729726663182818198653288919831841864012242706604935,24759336090339854079727788411927450859757437360253088493519857787052738408672940751488634201306301035418272028116698752897244941892297608,564775319792401811496532919423133697724909898142339306287090227000941063634813784770179978337097204133806313284288438088082313,559173249695300336511119656050990706648659723076196050362315880693075977233220812831305685471374731292491450064553206144410506,5578372306820646640041435612390464306429127438541405920599893151726200524830187605317136068853716282370129729147356947339,588838136294762742499188228082284492547415044758779539055360991678678941017669615086577760131087238949631668835002392871281548,4626633635499628725104558699172953106809203605808079144839475491399979194804512468651769506389805732582418854348367004520985764749,310487140352159049153445205607365067585438062241021480667960742476982263977515215092406146963370051771696487912792230637997178493595657102,560908521613374739175121817389979364393132911116414056812065873776981988015586229515906801715483284628693510732944347412669327,323718597402859579926906009540574675009781864689449347526065610492288233468819660443580084971892479063234621134527089856417176277229872109,323717199973947152854136582321614656105662399915034483061908487306072639809368165447302251900314542261752559021060640946268963156023944188,23238612482852622938003934053403255117115991038,4824305979199128911187230043146865971090272294682058706971220007988007795829674373376064938190192900598380422473051117365835703295]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 29687573014218017710801061419450091153205277444933287373401948201468809649701816096138136052607702021928850141852963595690518126967266874107659472311425084627948016122709203028433024152240208474395973857421104990895916121008537814077449896436423742380692787892715203110541459617978312934765215936054175303707314061770588920557112744485697062265298438952872262248782715132042713944006898652463572528092693041617370054769048452816654531760942455191737231221474490030678632553223326098543564943219485139684716872423621450221828740002950078836760660401218987106178381007521161902879944353043162395895027310423048471843413245459635218118371108900707819939359381512470269127805029359220639102076914660822822543199220244866434478991708481421686553223014159513641838594857244667503182398232168118305541234653182166903400212004778255911492586005605449367098970050208217353603251919301728477301150794366310643115442503325044460741098307808519537194666616946948056921298385115290069769732541794794783488121300294671206001462608218802319182065877446475364087093816405238298770126092209548188090257616578594903701189225395285219064788913740211896764020461174412849443760767645089119519958776507148943794009463970267047496569246200058862753204991449609663575933047939797435038638610278137098994540628158940882473285033024529958651923130210514772342005464296240677456307780687621541288321798314934919001192234656171274201716646695883665488301604840337081969353337320162992744558366101670022762115537034861604463292552312980121352050070308064968167149077594045120799863908240573449431793081883623717844202309014080848058166742377659003491710846708015853564300067707687297148767549327533389751093525419793837035014232260339746758023092902764773683143612410547036766464993501630960238793688199941171698246540929861131841321338337142168071191272942885957445048776273870707982364007209936161018716697888875941259478483562704452156672610604696354812432829738209199042628869330008791562080267178035175440762725563833633521641843878900238081521406207865712331149752984432626098996224223796307263855375643683221238845005593442085382822695875647740676558003888380906411142198197486333555407769446227538838363526581309017190224618723860965002070702440645125773987131601166791561255504396539816025833472504431747988076163998296669990611009314078381181966172036155490270762091065516669882284966452063911626037819541260550448380002474066487375845544141140363738531486679913465650196774161428761946722540451746187743736993176426724377373023449827985765853159934080358015481284773118067550210639860223036344131849783162567447782998121428101145123328159101062543601877660091553077464775910601522929170608197240027646704212590742544425024204568963893604863435090781437590806881229118534686577638774769806277540020816116191716434063750604780418869458324622928793097702449658968831129691777511926028189864102948943190872531790468620705267369421350034822419038395819454212479036924641702119258600172824097057696259726333948754732098153488039444218082927060674042605526539652341548318699397339825524267949551614225468395229034061491543176723271152758221587334346562665505839410990950367711407996561617049386202925564965143939889761968980049906161156065334693608836054538491477532843925142308703683877083757278299147401796191919293883239986272176036)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [71879655309419280101431661709214764771954086983747926841702096331061589022600535031532148306814837962539633625524798071812,29856974740725743986936139279148050,297767842768954025997260547760104416277,40242836246231619887554211526124567,196734181878692968323995854476166865949,11010205320123730321662732990636512262117062784849701610737,71879655309419280076792829040400550178339768459987569589581213586031636843545625426765293392353594043583088508840481760502,51428221709605346413512147280047970172886074761875486157055370,588838156498144877067055099035523482790563138978603970939563613761434199253727926074863258886868508483471368696167894721078738,177986093675981913451569847585340710419091857458406703674035248383648739794138117422745784148327162776219259194505314928558169294711261572922165274100,323717216610644222432245772538641249314224484462811451177886840129142950986699532237301435918391213799517574509247509053212887604397188607]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11660678093655404299676938885145415206827519289347726012510598655492233677724329388744809661347889875000408762814655809821973604812988999533164439350687069795708573406281599320920552594923183471361212344728301742114960587004035133410393219097469470308557434766409563354522554353410519677939639252215395993778400171158292276542744194959326128021603404523082763296769792054062856580547220166265248273108556722886246981119730323381384460382529376211606843804894617757842724029781390275225268315659290068595338319483466552039882424310328102288798578093174476315471853601288644519300242365952908379195502357020336008346951247223117597583742890487530354598799985131655343972189653149888559062632962148036717908919218964281207380986548753329672119833151639738206894257031750314278397194431347340785492487952630100771773975773240555783431623999548318539364503985678914745228300838159612203963807119698772711686609206124144638599780049602910962468398969411518046910534733094962807991723993441771018147219302254831906992140129244385343719779314400550617911275725121021210205268934721581746356454485036303891845433797381206861176736393944166095678463475514993282977550233587156359701028547403108050979759239159988047362402581216363781798038510314494958904162948604361381793452526177543717061771021452456285485470106122008796149559735543730492855667404378228190189093147847421304548883771031435763589986849277611612837366476011874858860178223638525923654542703252013232806405622988435442570415722469036412180868231681978959672698744350733764937637391002673640496370449758156550374623181726249162407707024221189786291791914228382812490189476910221929042522522042915967497096809301753460801497262853042796183551304593506278680234653860449495538946942715798247176197092294939266650104555227990753182054825229767207596088160793458711182667995086638879645003023913427515787010068069737577393286882567081673516223554983925105805098530909708657044217218448480854537607904558985962059855189540484324135635032852420958728781545463146182944244052620711820742645363091806470152880291321223546192254523714831315304851982915702634473196087055442555959793593619492102644434539743252140986081713009804549475575804104154022091374133759831021979340078290482418585772781343951479707854444987690012380658589124921306931043593508332079257498973230125227655516671833762797756200731282101685263210677521819046804940192871878640539605107024097072554083335271848190935185309948845171949551725678237950685461965317346227825224718188490279228597715286024888221055603746027955269453659982465794273258249944000101761057995152328195812585758945296298147084289124133429826030656339314914454265535557417935639500019786152317817900399794752227886261096238266513307741410685876475173134529637186984078413295533162039041429977930603419574812577052130053680)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8774371986013095712499124638720770285441866267088326365913666715935090822754162189041944036057115902309133664603186799,306399171608541202140772594825159462679812039734887692105522383866912687219089681659259624813751798330034120050315277268678438011225089653,4671454717539370922333728940781572181818647539524469020254338327813323452134158288248900369448973645129451987834120804231305864831,570245937173771770713900592376407705949880766647005992568227102992542843968789629800920837355256164060166117121034730275448457,4671454965465642123064269934882864555450301612729992680096496904179208821969053953706946845323122748962708061791111734330285729426,244591987919657472651088220817162938003,69610099752657686854724193405323206292710054522339598702176160033244864205886673483296724246281759785510099232662780749460,69610099754912287734187073304097107665627818068620253949128147109123863538557594147406748352006910823959477187573438326421,163707095806919658788790017937275737327956582180504,570245937198398024586647141884082106012470525275180829612268035134190603573543043895910933246976601151924731290065097008981662,362233777308130038105880238570134939296,38803199170247925010986973952662101699307175,184169367571315322725134444112179844047429137704618,11419244798079120831318392230103680640201270955,297767842154857184857697454617018771116,35977481770023528881998731229396102472115886,35498353562520027586880086589658481832339119,2382254672127361410579287569589713220349879457523376,588838166586293383821141506573927612674165777793574593874472654615531215253113515842827720377942313794396461139827887555323569,364227619351339521777240319004015732405,36348613544293942338454814940211051,2532120709826915751199292313012225919419677382010161593048668328226751571983111053165253776967301051486773053751749093236,5568285393234369653363092178128901613247695997460703657629717144936816556844016191901886297591174506565609905794205198268,2532094848802872668294868970760267565202486662680232661892433237493011188991458853825111427210732426484298618038103681004,2532094848803092857601019617145823009460427110483470540387198828739183817814920773938990620913396196005830552478705362925,8589247504806682855256205294,587020242497058107142950653594999096794269892000038944347389965844009161803232714188039946966144958737285090370002593469540335,69691377136633296910143003404272,69691375925493147428529279969265,38313243082525767351176026633343068502337522,171958839053606102250780100489586961650743832103424180612294327360853598767731899580345363429248454962752054368056242959842125811,38313243082525767351178093281168873294505972,20991069220407744290373171091938893941198382211873150334895922006070963233177212752557940992629498524033869073663118763206645,20742921001393132898671566608468111894138770740676465966222814727850823043410875931718944547112670955057913257516073010440186,20742921001394786382742255178331997166741624371510838623168802672559668604837709633270990726546556437540200184532684874295295]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 27770876790799521006269534775274455335265010736315716919698197391122878598753790991575185566559981550946230916077959725672556444025548129095637963913318566810014907270115394885155699732830519665942232599329451138770384836265849906937903542951299485341579062379071892488430414154261461089508735846599781591037712848807118574631637392022221562188548645804059439888787784894989018860519189440337692262195449419372005048036634443498808819596939015494151691404261315677184222262064739370313730023899386252485864394749382728415297692923265718960606907249776319241849526754722929896987557741185335225170040547444764866305609042763800095847434012845082300238477031979653690897268223701273223404663321829542700502147020359851685644273038588032655056047102577514179554799066775052500993085333469702736995279569574124521637171595526404355441961470881320419031735345697047104476433096882265955878798465971976071907047829874017342123108546222414505209684651035804629389284479304765533297991755889128820924441912896611529422031832533524409206140167062119562976084912777472268266544033532323572212627847311483620178809650911793507472849217636504738392611792777916806522920783850684129979232811621265577846141620552147398001987404500422408583593392215478613179813628634449990361828081426823014679989507881345831259991434699997793432042816795111296519364891189494748148192004507408984461320069219826322407840047381758851352924343434420554882702035232127443481013868990013047296760448144945326820004113848152636831886872466302129759703150617931117972284941651255486714257252519083936087311517927600994264121659134589567117511994535389058301793564043061386318941989804645010225951240696250146331743881821433145561906835922716693584709502437803323036789112973694038935143128678560335300289326552496657572654710437095062307519089867652820179299240983912800300172246796858648493697167825504411719800437582262537848184699827122562234157030991094627918305866982951581208620527353911122127070519317640027523826880126499820100469201096109869375672009786807355844937175418724388276319541783926651874527017474099851497839877101146395298736221125362704640928853611027469170010761046141388390839271699480739520131576045167267467588344339905265766037087433571544713394004584695919816789954621380619478819653296531445713682995518172278151840371130990964915934883923368666036711416886316414683937603193539422140740586381195176151144671879951080767383610253809295688328691088848482055168889663423225772274391245380834545204294341354610366004093497337924379749484735804287712032512784970515857963039371778316337661161790642153017767739517738893450979443555612181065659134433029853026188897709846964735081002893456424872564944586816510895335261541561433670738312448915379313128304672679781710364696436229808361755983235959523510492721411938402222405510967414205333274871053194579422950373621403837514865298028103637415492646863604256678342724840)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [309093609473006917516463497407259224267881672690458088607907396045121870202365981713504580877307531943691227968415863,66654634071727800977410930090800705838875754394809687637821470445190047347327394547873182686121299764094254628529068157333,671103149185843596998863298125610208840936137746666849608425500518181604684688969238278841575939970054495576971651486,69610099753709833931806870691417693600071677510603904484087087335321730561133103126548068828953496936786475611621087619489,4717485366536225698895098000005678492912246303301993688930879130448893625321440653458230740119029052627330988407497081601814276518,370973704793714567072095213003788860902424735604971277775607495843233299339454007400333768504241613760187044861079852622628891050,368942858124720762128735116417034867370970904824931740066619144341077545269107976354233864318558091609846770984290636307919645102,167102995180232298413995388809860454779069322209998593282843666358308801340926356755632662699589436374516454205604797282626604871750315518384,69610099752657686854724193405323206292710054522339598702176160033244864205886673483296724246281759785510099232662780750257,21038362841703558601648008716637856837307025755794378650879313569192642294104421282316418800287676866313818517892190141441771330975906263537396153,570245957375920638710840717362115752564482550807405660879171693190697902986094314073562566791501120862751847888594216346036666,1392033864445235566230875834102214164985938426272585757360048217496527720841063145572936776318745028613589386369589374100518715107771,1392033864445235566230875834102214164985938426272585757358238524376941904937531498534435623953704690016700495768505452901907401124285,169926008843412544705917460217555440061760061800852744536518433606342275143597734141654533892469646260204566687710993149084150206,169926008843412544705917460217555440061760061800852760821879207867980870309269832228476443041674508867519736881621090595630066111,11403541417535369758563334832965338439564807588025022220699617589078651696866383243682227827667257356016349723587906979537146703515855296,169926008843412544705917460217555440061760061800882405406306760291480807214380696133766599661736258678062507545881789810664909249,1392033864445235566230875834102214164985938426272707248275463535379721398169995209364826450468897428829202632186868506961770287573442,8151566181430924388969851331,11403541417535369758563334832965338439564807588025022220699617589078274229636251416329257479318752208969898346474726099102108918114003396,20742921001393132898671564967963310554414070044049409279947158457047236268003271871651717576626834627576845621818623357200837,2447661063330045853777791576620619288329800848878022,546263715109730422774570265424494449983157478735862277837941967791109181119444316241316047860257941631934959190943161569618375,45036969968684488676267525228503030422118709453441201328343100928888904174952316566203093350396750776961995926977213804685768,2532094848802872668294868770503333807911873784674000156227092762813037760100262622072794408977658818871931899246020766153,1392033864445235566230875834102214164985938426272828665085750771932486528423248199901009156073134293637474301519368076016086295882186,368942858054103747535327297781252488301638126081673846596892283335390646348984219831950592673412598846996274287418338511329274316,368943106131682346899944400621809835001866102560902398851812635054765281677066488695045234305236835545027967012600250988304116174,373681555315970848857231729549788737815356107328390366631644997619292222388648368421920190565668714706815500820395618420629023184,8153984328218058826672089553,20742921001395988836544635380744419647049889899190848739885548745283047652699264928575162631146110417982276882163667405220306,680953650734942216801933058150646112292206072564283211275412573869243035127563271891132408139661198964697233969228243,4763516511789146224080269840854264103116480278211884025016269437569174278541715031955388401271572826359271522297876126641883818452,2447661063330052499917770501199983807378297463876053,169926008843412544705917460217555440061760061800882405405423269359224947172989560715857422854745832636763641715389783950992976342,564774613708450772107490074215403917365944125431935339903538074706117380870493734796541227206056420438041996558889321173723608,20742921001393132898671564967963310554414070044051218752305222634090159927765099048270730708019795862211822369593253345470937,169926008843412544705917460217555440061760061800882405406306760291480807214404641376592629175148107850361731126875832609449028058,169926008843412544705917460217555440061760061800852753583990193516773710141705423187376423337983267770376596824794026161484179931,4763516511789146226184986023402153012419437600111730671794874628687136316003360342694574992185172855889201107454053573672501881308,690804152284040836605002818175682015743476007381899572942399647220304465570437574543985974703382427874898890966804957,38268557045338848717782463719075195361144564073875027237606870102165437116544435313658614084096394194629156123498165085653319158966750,169926008843412544705917460217555440061760061800882405405423269360871255248423637201863919201816638082993382667932248068050758111,169926008843412544705917460217555440061760061800852745441585869503947203776420685861049850540445268521283030413697668685496429024,37402242627995752214449178396480480426997164507796918258907988138203291245809369599482312809894367593058674734905960832328041855298017,4671454717377972913620025559356823309713283791844641649794015154674666685228163825450630769859117161568742055776948648678833367523,4671454717458675613643513002558289359327990788020424762654625431274661918853174371939046184036012971447627759998657447925215504868,4671455213351531192694281208776585207265792292540095095358994491382412443357630307259946376766243463363692858517513072014002334185,4671454717458675613643513047354824707693553418451665714228425093037365347242263050060874082116797227839447680601748830107157506538,204621648563713196595010806372658126017259879115248,38268561107775824243102076845623518710405321935613075554897242512277843705177314152053085923274682399917832960149489311048884809738738,4671454717539380773737540401651103610779782147312088134403857445278728724989825403794126006096212035731243843999186930793713871347,169926008843412544705917460217555440061760061800852760820222721335007622713365501999591616735561263973793596868958238794353584631,8136552010708960080250357677099695536972137987647666947976253716453863201578051092269675601056166330373576374010096120,169926008843412544705917460217555440061760061800852753583327625867481816091710385798228282725971910729269002175432828889252080122,173989520337533958969308648371490565791040272511453983949614996495403757354603931329005052788713574062945233954647183702244829692,169926008843412544705917460217555440061760061800852753583769351120232166130069763004691848626496440657137998985702043426467457533,316585083884869721500456081949053077208572901102796245277896447461656847904418026259324178101076017650207807051317649534414918955560970751]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 206621022111722570271282593714481402726028229571608246749973247733771477424216768697413702076506525887827582545320070082973374150536907663216591612667161810210354227492505818200220591694601941642039769162210590402123346351439681922207690301731045812076209231874426910577731113848830337422958952027042344426478754127761792403745519227309677210432004721684205542683810181402944591017163806120651891626000256589812189145003834955840902829891200715607761517546730009549977056287864916023062864653878695886116755659971131751979019851977322507086468392999190714837162873313503052739297841025210816384392191311895307383778877379403334705289500384324119521086805410054751346335058631177435260917255390279893604093417952007628146923450552136587058007204458998271297160061727096013054387129983158764840822885681336766933890954135108477804684629925632477209738401077323863373655366150302866699259660708529570262485434149533080175694123671314144708707779091183749251019693463440552609024689014269323794967027828969720672068492578617615192126125613485901658158718474811325900385848006055657140362910056662400697929943285354766069992584154676567230763188013704715248317189472223936016664312977615871568780110469205337907944797762836700531520626066375703289557206581621068927370948410925011505046353800174177998355357453120884821072768571831150940884514615558388487527656121736307889664357015305671273968699882794285689495609087827087671385013175138048393338564282312020219962644185650255829326669717357625861059528628448156996588013920685306936178388565152050513497220944937620872040711411330997592052867684794016918992308936678837592396229922913996787211969358490506617673357865899874982775152591642496674483863809207215846718308923160914803175720823349336569926460088447509366530960450975352974326521398484813617059241969603199877158169573213280581661030246317087328877010923018212010636924623759641807894415615367824679750875023545248474450407102839042447952153782665435247875710074049154481512095805873589833237860414048022394484358753150564000222345192637960627382829178101226232463629535273781021721207788550511543771367279629822712672571864394051508529712396782544375984012563220645027020926300401421941707275440293784161162816015848734117001992428181830813721047759532289993150050784372234892489635126069396853694965155273543607922846940759999664906286029319288388337594123305143694853674094338060762135011816689734834806798795162557462156097477318554697981652489261200644367771500003023789159957737334525467514832246874222563556297274084283849708865970149231783960746442889875551681389911717107004302149741361307843737086828333910758559953909443087924475100692302971978230211588339144434547353681339907063705982095874018656564235177444845762044822409258316682452321729198408754856358783137672434298293631099082578513244730151278625744931625630183891378446248158369081070439127500840891164907262061785966008988673034106216914274822404806917432961077733925007754592811016051567356503817267229118924413348520961915227632070903347834146554401673273176192610109434485980443097507980038163214933138518138986420)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4717485366536225698895098000005678492912246303301993686215787102427776167884383452579342707881806716035743267577452872878975461992,8136552010708960080250357677099695536972137987647666947976253716453863201578051092269675601056166330373576374010096235,69610099752506958074165556330632278023167175478008759861490936036855737386554512100733509328055386718296012266262677793461,8301547911656361961951776157519046919780909395842741005898287195084142161496195661704972840998496914619454128719506204,570245997723573480329506072948249851861253965432690903405330483737599788354891381145625748619441762642263894397922223977507615,69610099754611674283592022650927254149238782929116166582867882165673330294201471392192078471243557352166226793585350650720,25022830042929340718097459858744777544776002416,313532147418823388873320695852149893194951072025265785656275334544149584073002783756010208880724975379548060819174505003546681255546432376,69610099752506958074165556330632278023167175478008759861490936036855710445963857321414144537275176418726650051349037820833,4718034869552396842762742892678171069223257674733465484568176249572094647558344036020790458272031174432715149219858861792402975664,69610099752506958098804388999446492616781494001769117113628274630977035448562295700314686570533466821629171853283125472219,313531276590691844754281677074298443859091445732517051113483856971598145923471383464939337383545839947205369453713881031170502744602684383,313496019309999899543768830177865017672608036110918798899596019048101191785101661254366373320047251324067440727584241516036261422209018879]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8722546324236361679976644798269026881551307644012742241548539257178487486682869457127061690918602447262546604164537219753468942570697550720626571772256283549922470555595301221789488966373633379966047853035038800047819865358997680265086490293337432477551328930008375436222429062477430160567671135594101135791138128403377951778005891152737275479591558316447383437587437832922247942586049527599565790304779756362689612139987973276761107667585473728072713629188223238247502242316214418500789031346258014724470377739513952031418103069732969115938238299397878587956770600147365335329976013509988703020347484608951123917482849060999486014874090373108789655828818187319715238927094684925428315520973539772917966341354743764761794916649663129672245763663218124828649667827123377574501410471061801177202024887967572247306325295031403517927807341834889787928015182873328347286587322350793506678276115656151930641670046545991090895271915041031707784776880560276384040336156841426726012020738485933557371001536856028771563180120949277006543325178569571942984958778902321954806363141253247848635236873324492915099317586590576200976217654429197320714430445342359635513182688496242291822082567003527380122114241138364450910312093952727764168470985217243495473496344120143782726461627021683438701469331147430397010340412667252856050271350886498979475967549398250273633214546543263672001389974053518724506842441623171905904416387152040111709864739630918744867100253006727578725172359931636758812781712547656715844768168436385781942913723503104596040669501683198541579573151715894925262090922777167515736505302542062092431451396091247149219571402379637155407605138330092389986072895662155452234571558931544613027268340317815683419943302732859100272233270366557195949061138861900087728635981095874218194476228913480563152423288806224515517365878079093241244210906092978322196591994631522455442592447830580972308856717588050445665742621785423901783814774919845911956958458211628801461352452024754495352327123081898207649141923507187858137614976608848242370786302429012310265268352082530939934633164987602427528685799962119824351905217931073879971360016176413691391207281215911499272735876632176808014334017071225779638861892195332883380138641571761733042829686845662852793376762969489626127833441592131292210283958675606057419975359450224608054063350603102751142597555989374726698224106299647091680014265011966451709842911527476121424327221218074440770822719148810473121678719724104652928351523480614468896886758318271392718548038656827785424674366802323243251239434032000988138665245463117767693073689201931814662461233920997369052338536846559814529381919089876997182343797243975357584234361263827403874445391641444233651384590982065434359199349461879154836777589273320589734982860378374931511081721995945073254864679276483333638298538738497687257824265546690325369045878328899130196045176345260676815361615419789046911469574884415902183128193172616)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [37731153500122914735896420039286223171828296552211044931128477121655763877101012629619422431250547007694011739228]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 93 s14 11264 (Replay.Compact.unpack 93 11264 1279473152551484214399568405456546060014738893935536997389220506284882398958008331976810085280474624812569884097395398335116665160298731573382246572375227175160673107483265270157382811457489195757756826863027430134642856568738312428354369638106636490818093859322067441938113919409671059726447610836534322087923656271490995201220750928892828003618072278626618346801233753011560002062486672300784780792069468934598896550552816540036882896288532886709185907483354623042561708348398856388743515147658281008337229186641773)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203544637130600976691304065631177668789567186403118285384 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11356
  rw [show get s15 11356 = 3618503004345730155203544637130600976691304065631177668789567186403118285384 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203544637130600976691304065631177668789567186403118285384)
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
    (b78 : f 78 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203544637130600976691304065631177668789567186403118285384 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203544637130600976691304065631177668789567186403118285384 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=32 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=97 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b15,b16,b22,b23,b26,b29,b32,b48,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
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
